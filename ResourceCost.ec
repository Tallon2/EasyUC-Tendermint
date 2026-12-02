require import AllCore Int List StdOrder StdRing.
require import MultiRound MultiRoundSimulation SharedClock AddressedGExec.

(* A forward adds one recipient record; a broadcast can add one per member.
   Printed and private data are charged separately by their encoded widths. *)
lemma forward_adds_at_most_one (book : channel_book) sid h owner recipient id :
  size (forward book sid h owner recipient id).`1.`3 <= size book.`3 + 1.
proof.
rewrite /forward /=.
case (lookup_delivery sid h owner book id = None \/ !(id.`3 \in book.`4) \/ !(recipient \in book.`2)) => denied /=.
- by rewrite lez_addl.
by rewrite append_book_size.
qed.

lemma delivery_increments_marker_count (book : channel_book) index :
  size (mark_delivered book index).`4 = size book.`4 + 1 /\
  size (mark_delivered book index).`3 = size book.`3.
proof. by rewrite /mark_delivered /= addzC. qed.

lemma filter_length ['a] (accept : 'a -> bool) (xs : 'a list) : size (filter accept xs) <= size xs.
proof. by rewrite size_filter count_size. qed.

lemma skip_invalid_length c xs :
  size (skip_invalid c xs) <= size xs.
proof.
elim: xs => [|x rest ih] //=.
case (valid_block c x) => //= _.
apply (lez_trans (size rest)); first exact ih.
by rewrite lez_addr.
qed.

lemma queue_length c s p : size (candidate_queue c s p) <= size s.
proof.
elim: s => [|event rest ih] //=.
have unchanged : size (candidate_queue c rest p) <= 1 + size rest.
- apply (lez_trans (size rest)); first exact ih.
  by rewrite lez_addr.
case: event => [m|q packet|q r|q r v|q r v|q v|] /=; try exact unchanged.
- case (m.`1 = p /\ m.`3 = 0 /\ m.`5 = -1) => dropped /=; last exact unchanged.
  apply (lez_trans (size (skip_invalid c (candidate_queue c rest p)))).
  + by case: (skip_invalid c (candidate_queue c rest p)) => [|x tail] //=; rewrite lez_addr.
  apply (lez_trans (size (candidate_queue c rest p))); first exact (skip_invalid_length _ _).
  exact unchanged.
case (q = p) => target /=; last exact unchanged.
by rewrite size_cat /= addzC lez_add2l.
qed.

lemma owner_menu_length c (s : mr_history) p :
  size (owner_commands c s p) <= size s + size s + size s + size s + size s + 2.
proof.
rewrite /owner_commands /= !size_cat !size_map /=.
have cap : forall (test : packet -> bool),
  size (filter test (map received_packet (filter (owner_packet p) s))) <= size s.
- move=> test; apply (lez_trans (size (map received_packet (filter (owner_packet p) s)))).
  + exact (filter_length _ _).
  by rewrite size_map filter_length.
have cap_two : forall (test next : packet -> bool),
  size (filter next (filter test (map received_packet (filter (owner_packet p) s)))) <= size s.
- move=> test next.
  apply (lez_trans (size (filter test (map received_packet (filter (owner_packet p) s))))).
  + exact (filter_length _ _).
  exact (cap _).
rewrite -!addzA.
apply IntOrder.ler_add; first exact (cap _).
apply IntOrder.ler_add; first exact (cap _).
rewrite (addzC 1 _) -!addzA.
apply IntOrder.ler_add; first exact (cap _).
apply IntOrder.ler_add; first exact (cap _).
rewrite (addzC 1 _) -!addzA.
apply IntOrder.ler_add; first exact (cap_two _ _).
done.
qed.

lemma ideal_history_step_growth c s cmd :
  size (multi_ideal_next c s cmd).`1 <= size s + 1.
proof.
rewrite /multi_ideal_next /multi_ideal_step /multi_ideal_finish /=.
case (multi_ideal_guard c s (command_event c s (relay_command cmd))) => //=.
- by rewrite addzC.
by rewrite lez_addl.
qed.

lemma timed_history_step_growth (state : mr_history session_state) sid now command :
  size (timed_ideal sid now state command).`1.`2 <= size state.`2 + 1.
proof.
rewrite /timed_ideal /phase_step /ideal_history /=.
case: (plan state.`1 state.`2 sid now state.`3 command) => req timers notice /=.
case: req => [| action] /=; first by rewrite lez_addl.
exact (ideal_history_step_growth state.`1 state.`2 action).
qed.

op histories_bounded (g : mr_history global_state) bound =
  forall sid session, g.`2 sid = Some session => size session.`2 <= bound.

lemma histories_bounded_next (g : mr_history global_state) cmd bound :
  0 <= bound => histories_bounded g bound =>
  histories_bounded (shared_ideal g cmd).`1 (bound + 1).
proof.
move=> nonnegative old.
have raised : forall sid session, g.`2 sid = Some session => size session.`2 <= bound+1.
- move=> sid session known; apply (lez_trans bound); first exact (old _ _ known).
  by rewrite lez_addl.
have insert : forall sid (session : mr_history session_state) now, size session.`2 <= bound+1 =>
    histories_bounded (now,replace_session g.`2 sid session) (bound+1).
- move=> sid session now size_ok other current.
  rewrite /replace_session /=; case (other = sid) => //=.
  move=> _ known; exact (raised other current known).
rewrite /shared_ideal.
case: cmd => [client|scheduler].
- case: client => [sid config| | |mode sid h p v] /=.
  + case (g.`2 sid = None /\ well_configured config) => //= _.
    apply insert; by apply addz_ge0.
  + exact raised.
  + exact raised.
  case _: (g.`2 sid) => [|session] present //=.
  case (is_honest session.`1 p /\ configured session.`1 = mode) => //= _.
  apply insert; rewrite /ideal_add_input /= (addzC bound 1) lez_add2l; exact (old _ _ present).
case: scheduler => [|sid action] /=; first exact raised.
case _: (g.`2 sid) => [|session] present //=.
apply insert.
apply (lez_trans (size session.`2+1)); first exact (timed_history_step_growth session sid g.`1 action).
by rewrite lez_add2r; exact (old _ _ present).
qed.

lemma addressed_history_cap (state : mr_history addressed_state) req bound :
  0 <= bound => histories_bounded state.`1 bound =>
  histories_bounded (addressed_ideal state req).`1.`1 (bound + 1).
proof.
move=> nonnegative old.
rewrite /addressed_ideal address_projection.
case: (underlying state.`2 req) => [|cmd] /=.
- move=> sid session known; apply (lez_trans bound); first exact (old _ _ known).
  by rewrite lez_addl.
exact (histories_bounded_next state.`1 cmd bound nonnegative old).
qed.

lemma addressed_history_prefix requests :
  histories_bounded (foldl (fun state req => (addressed_ideal state req).`1)
    (addressed_empty<:mr_history>) requests).`1 (size requests).
proof.
have growth : forall xs (s : mr_history addressed_state) b, 0 <= b => histories_bounded s.`1 b =>
  histories_bounded (foldl (fun state req => (addressed_ideal state req).`1) s xs).`1 (b + size xs).
- elim=> [|q xs ih] s b b0 bounded /=; first exact bounded.
  rewrite addzA.
  apply (ih _ (b+1)); first by apply addz_ge0.
  exact (addressed_history_cap s q b b0 bounded).
rewrite -(add0z (size requests)).
apply (growth _ _ 0) => //.
qed.

(* A list-based append traverses exactly the old prefix. *)
op counted_append ['a] (xs ys : 'a list) : 'a list * int =
  with xs = [] => (ys,0)
  with xs = x :: rest =>
    let result = counted_append rest ys in (x :: result.`1,1 + result.`2).

lemma append_charges_old_prefix ['a] (xs ys : 'a list) :
  counted_append xs ys = (xs ++ ys,size xs).
proof. by elim: xs => [|x rest ih] //=; rewrite ih. qed.

lemma channel_append_charges_book (book : channel_book) added :
  counted_append book.`3 added = (book.`3 ++ added,size book.`3).
proof. exact (append_charges_old_prefix book.`3 added). qed.

op allocation_total (counts : int list) = foldr (fun m sum => m + sum) 0 counts.

lemma announced_rows_bound v counts :
  all (fun n => 0 <= n /\ n <= v) counts =>
  allocation_total counts <= size counts * v.
proof.
elim: counts => [|n rest ih] //=.
move=> [[_ capped] others].
rewrite /allocation_total /= -/allocation_total mulzDl mul1z.
exact (IntOrder.ler_add n v _ _ capped (ih others)).
qed.

(* Work charged to a list-based realization, in addition to A's relay.
   T bounds the prefix, V bounds the public roster/configuration lengths.
   W bounds represented operands (including generated numbers), Q bounds
   a policy-hook evaluation. The arithmetic tariff allows schoolbook
   multiplication; moving or comparing a frame also fits its width tariff. *)
op word_work w = (1+w) * (1+w).
op channel_visits t v = 32 * (1+t) * (1+v).
op history_visits t v = 64 * (1+t) * (1+t) * (1+t) * (1+v) * (1+v).
op hook_calls t v = history_visits t v.
op hybrid_turn t v w q =
  (channel_visits t v + history_visits t v) * word_work w + hook_calls t v * q.
op hybrid_bill t v w q = t * hybrid_turn t v w q.

(* The optional local backend reports table/list visits and policy calls.
   Bounding this report is a cost-model obligation of that backend. *)
type resource_sample = int * int * int.  (* channel, history, policy *)
op resource_within t v (sample : resource_sample) =
  (0 <= sample.`1 /\ sample.`1 <= channel_visits t v) /\
  (0 <= sample.`2 /\ sample.`2 <= history_visits t v) /\
  (0 <= sample.`3 /\ sample.`3 <= hook_calls t v).

op resource_charge w q (sample : resource_sample) =
  (sample.`1 + sample.`2) * word_work w + sample.`3 * q.

op resource_trace_charge w q (samples : resource_sample list) =
  foldr (fun sample sum => resource_charge w q sample + sum) 0 samples.

lemma resource_charge_bounded t v w q (sample : resource_sample) :
  0 <= w => 0 <= q => resource_within t v sample =>
  resource_charge w q sample <= hybrid_turn t v w q.
proof.
move=> w0 q0 [[_ ch] [[_ hist] [_ hooks]]].
have word0 : 0 <= word_work w.
- rewrite /word_work; apply IntOrder.mulr_ge0; by apply addz_ge0.
rewrite /resource_charge /hybrid_turn.
apply IntOrder.ler_add.
- apply IntOrder.ler_wpmul2r=> //; exact (IntOrder.ler_add _ _ _ _ ch hist).
by apply IntOrder.ler_wpmul2r.
qed.

lemma resource_trace_budget t v w q (samples : resource_sample list) :
  0 <= t => 0 <= v => 0 <= w => 0 <= q =>
  size samples <= t => all (resource_within t v) samples =>
  resource_trace_charge w q samples <= hybrid_bill t v w q.
proof.
move=> t0 v0 w0 q0 len bounded.
have t1 : 0 <= 1 + t by apply addz_ge0.
have v1 : 0 <= 1 + v by apply addz_ge0.
have w1 : 0 <= 1 + w by apply addz_ge0.
have channel0 : 0 <= channel_visits t v.
- rewrite /channel_visits; apply IntOrder.mulr_ge0 => //.
  by apply IntOrder.mulr_ge0.
have history0 : 0 <= history_visits t v.
- rewrite /history_visits.
  apply IntOrder.mulr_ge0 => //; apply IntOrder.mulr_ge0 => //.
  apply IntOrder.mulr_ge0 => //; apply IntOrder.mulr_ge0 => //.
  by apply IntOrder.mulr_ge0.
have step0 : 0 <= hybrid_turn t v w q.
- rewrite /hybrid_turn /hook_calls.
  apply addz_ge0.
  + apply IntOrder.mulr_ge0; first by apply addz_ge0.
    rewrite /word_work; by apply IntOrder.mulr_ge0.
  by apply IntOrder.mulr_ge0.
have sum_bound : forall xs, all (resource_within t v) xs =>
    resource_trace_charge w q xs <= size xs * hybrid_turn t v w q.
- elim=> [|sample rest ih] //=.
  move=> [current later].
  rewrite /resource_trace_charge /= -/resource_trace_charge mulzDl mul1z.
  exact (IntOrder.ler_add _ _ _ _
    (resource_charge_bounded t v w q sample w0 q0 current) (ih later)).
apply (lez_trans (size samples * hybrid_turn t v w q)); first exact (sum_bound _ bounded).
rewrite /hybrid_bill; by apply IntOrder.ler_wpmul2r.
qed.
