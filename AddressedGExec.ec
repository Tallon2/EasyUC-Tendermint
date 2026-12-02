require import AllCore Int List Distr StdOrder StdRing MultiRound MultiRoundSimulation SharedClock.
import IntOrder.

(* The height is fixed when a session is created. Each delivery ID is scoped
   by session and height, with a zero-based index in its append-only book. *)
type delivery_id = int * int * int.
type addressed_packet = int * packet.          (* recipient, immutable payload *)
type envelope = delivery_id * addressed_packet.
type channel_book = int * int list * addressed_packet list * int list.
(* Book fields: height, participant order, records, delivered indices. *)
type address_map = int -> channel_book option.

type application_config = int list * (int * int) list * int list.
(* The transport supplies this binding. The payload contains no owner field. *)
type application_port = int * int * int.
type address_env = [
  OpenHeight of int & int & mr_config | GetReference | AdvanceReference |
  OpenApplication of int & int & application_config | SubmitAt of int & int & int & int |
  OpenPolicy of int & int & application_config & height_policy |
  SubmitFrom of application_port & int & int & int
].
type address_schedule = [
  ReadReference | Activate of int & local_command |
  DeliverId of int & int & int & delivery_id |
  ForwardId of int & int & int & int & delivery_id
].
type address_input = [ Environment of address_env | Schedule of address_schedule ].
type address_notice = [ Denied | Wrapped of shared_notice | Announced of envelope list ].

type 'a addressed_state = 'a global_state * address_map.
op addressed_empty ['a] : 'a addressed_state = (globals_empty,fun _ => None).

op dummy_packet : addressed_packet = (0,(0,0,0,0,0)).
op recipient (book : channel_book) n = (nth dummy_packet book.`3 n).`1.
op lookup_delivery (sid h p : int) (book : channel_book) (id : delivery_id) : packet option =
  let n = id.`3 in
  if id.`1 = sid /\ id.`2 = h /\ book.`1 = h /\ 0 <= n /\ n < size book.`3 /\ recipient book n = p
  then Some (nth dummy_packet book.`3 n).`2 else None.

(* Wrap accepted publications in fresh delivery IDs, ordered by the public
   participant order. Each id denotes one immutable recipient and packet. *)
op attach (sid h start : int) (records : addressed_packet list) : envelope list =
  mapi (fun n rec => ((sid,h,start+n),rec)) records.
op append_records (sid : int) (book : channel_book) (fresh : addressed_packet list)
    : channel_book * address_notice =
  ((book.`1,book.`2,book.`3 ++ fresh,book.`4),
   Announced (attach sid book.`1 (size book.`3) fresh)).
op emit_publication (sid : int) (book : channel_book) (m : packet) =
  append_records sid book (map (fun p => (p,m)) book.`2).
op mark_delivered (book : channel_book) (n : int) : channel_book =
  (book.`1,book.`2,book.`3,n :: book.`4).

(* A forwarder must already have received that ID. A fresh delivery ID is
   allocated for the new recipient; the authenticated origin in m is kept. *)
op forward (book : channel_book) sid h holder p (id : delivery_id)
    : channel_book * address_notice =
  let m = lookup_delivery sid h holder book id in
  if m = None \/ !(id.`3 \in book.`4) \/ !(p \in book.`2) then (book,Denied)
  else append_records sid book [(p,oget m)].

op env_request (env : address_env) : global_command =
  with env = OpenHeight sid _ c => ClientInput (NewSession sid c)
  with env = GetReference => ClientInput ReadClock
  with env = AdvanceReference => ClientInput Tick
  with env = OpenApplication sid _ c => ClientInput (NewSession sid (legacy_config c.`1 c.`2 c.`3 nil_value))
  with env = SubmitAt sid h p v => ClientInput (SubmitCandidate false sid h p v)
  with env = OpenPolicy sid _ c policy => ClientInput (NewSession sid (c.`1,c.`2,c.`3,nil_value,Some policy))
  with env = SubmitFrom caller sid h v => ClientInput (SubmitCandidate true sid h caller.`3 v).

(* Only DeliverId can produce an underlying DeliverFrom. The caller supplies
   just a reference and a recipient. Lookup supplies the original payload. *)
op allowed_activation (cmd : local_command) =
  with cmd = Drive _ => true
  with cmd = Arm _ => true
  with cmd = Wake _ _ => true
  with cmd = DeliverFrom _ _ _ => false
  with cmd = Pulse _ => true.
op schedule_request (books : address_map) (sched : address_schedule) : global_command option =
  with sched = ReadReference => Some (SchedulerInput ReadShared)
  with sched = Activate sid action =>
    if allowed_activation action then Some (SchedulerInput (InSession sid action)) else None
  with sched = DeliverId sid h p id =>
    let book = books sid in
    if book = None then None else
      omap (fun m => SchedulerInput (InSession sid (DeliverFrom sid p m)))
        (lookup_delivery sid h p (oget book) id)
  with sched = ForwardId _ _ _ _ _ => None.

op open_height_matches (books : address_map) sid h =
  let book = books sid in book <> None /\ (oget book).`1 = h.

op correct_input_height (books : address_map) (env : address_env) =
  with env = SubmitAt sid h _ _ => open_height_matches books sid h
  with env = SubmitFrom caller sid h _ =>
    caller.`1 = sid /\ caller.`2 = h /\ open_height_matches books sid h
  with env = OpenHeight _ _ c => !configured c
  with env = _ => true.

op underlying (books : address_map) (x : address_input) : global_command option =
  with x = Environment env => if correct_input_height books env then Some (env_request env) else None
  with x = Schedule sched => schedule_request books sched.

op finish_env (books : address_map) (x : address_env) (out : shared_notice)
    : address_map * address_notice =
  with x = OpenHeight sid h c =>
    if out = SessionReady sid then
      (replace_session books sid (h,c.`1,[],[]),Wrapped out)
    else (books,Wrapped out)
  with x = GetReference => (books,Wrapped out)
  with x = AdvanceReference => (books,Wrapped out)
  with x = OpenApplication sid h c =>
    if out = SessionReady sid then
      (replace_session books sid (h,c.`1,[],[]),Wrapped out)
    else (books,Wrapped out)
  with x = SubmitAt _ _ _ _ => (books,Wrapped out)
  with x = OpenPolicy sid h c _ =>
    if out = SessionReady sid then
      (replace_session books sid (h,c.`1,[],[]),Wrapped out)
    else (books,Wrapped out)
  with x = SubmitFrom _ _ _ _ => (books,Wrapped out).

op relay_publication (sid : int) (books : address_map) (n : multi_notice) (out : shared_notice)
    : address_map * address_notice =
  let book = books sid in
  if n.`1 <> 1 \/ book = None then (books,Wrapped out)
  else let e = emit_publication sid (oget book) (n.`2,n.`3,n.`4,n.`5,n.`6) in
    (replace_session books sid e.`1,e.`2).

op protocol_notice (n : local_notice) : multi_notice =
  with n = Protocol p => p
  with n = Armed _ _ => multi_reject
  with n = Remaining _ _ => multi_reject
  with n = Stale _ _ => multi_reject.
op local_protocol sid (out : shared_notice) : multi_notice =
  with out = SessionNotice z n => if z = sid then protocol_notice n else multi_reject
  with out = Refused => multi_reject
  with out = SessionReady _ => multi_reject
  with out = TimeRead _ => multi_reject
  with out = TimeAdvanced _ => multi_reject
  with out = CandidateReceipt _ _ _ _ => multi_reject.

op finish_schedule (books : address_map) (sched : address_schedule) (out : shared_notice)
    : address_map * address_notice =
  with sched = ReadReference => (books,Wrapped out)
  with sched = Activate sid _ => relay_publication sid books (local_protocol sid out) out
  with sched = DeliverId sid _ _ id =>
    let book = books sid in
    if out = SessionNotice sid (Protocol (2,0,0,0,0,0)) /\ book <> None then
      (replace_session books sid (mark_delivered (oget book) id.`3),Wrapped out)
    else (books,Wrapped out)
  with sched = ForwardId _ _ _ _ _ => (books,Wrapped out).

op finish_core (books : address_map) (x : address_input) (out : shared_notice)
    : address_map * address_notice =
  with x = Environment env => finish_env books env out
  with x = Schedule sched => finish_schedule books sched out.

op without_core (books : address_map) (sched : address_schedule) : address_map * address_notice =
  with sched = ForwardId sid h holder p id =>
    let book = books sid in
    if book = None then (books,Denied)
    else let f = forward (oget book) sid h holder p id in
      (replace_session books sid f.`1,f.`2)
  with sched = ReadReference => (books,Denied)
  with sched = Activate _ _ => (books,Denied)
  with sched = DeliverId _ _ _ _ => (books,Denied).
op adapter_only (books : address_map) (cmd : address_input) =
  with cmd = Environment _ => (books,Denied)
  with cmd = Schedule s => without_core books s.

op addressed_step ['a]
    (core : 'a global_state -> global_command -> 'a global_state * shared_notice)
    (s : 'a addressed_state) (cmd : address_input) : 'a addressed_state * address_notice =
  let request = underlying s.`2 cmd in
  if request = None then
    let f = adapter_only s.`2 cmd in ((s.`1,f.`1),f.`2)
  else
    let o = core s.`1 (oget request) in
    let f = finish_core s.`2 cmd o.`2 in
    ((o.`1,f.`1),f.`2).

op addressed_real = addressed_step shared_real.
op addressed_ideal = addressed_step shared_ideal.
op lift_addressed (s : mr_history addressed_state) : multi_real_state addressed_state =
  (lift_global s.`1,s.`2).

lemma addressed_start_pair :
  lift_addressed (addressed_empty<:mr_history>) = addressed_empty<:multi_real_state>.
proof. by rewrite /lift_addressed /addressed_empty /= initial_lift. qed.

lemma addressed_step_pair (s : mr_history addressed_state) cmd :
  legal_sessions s.`1 =>
  let out = addressed_ideal s cmd in
  addressed_real (lift_addressed s) cmd = (lift_addressed out.`1,out.`2) /\
  legal_sessions out.`1.`1.
proof.
move=> legal.
rewrite /addressed_real /addressed_ideal /addressed_step /lift_addressed /=.
case: (underlying s.`2 cmd) => [|x] /=; first by rewrite legal.
case: (shared_step_pair s.`1 x legal) => eq valid.
by rewrite eq /= valid.
qed.

lemma lookup_delivery_sound sid h p book id m :
  lookup_delivery sid h p book id = Some m =>
  id.`1 = sid /\ id.`2 = h /\ book.`1 = h /\
  0 <= id.`3 /\ id.`3 < size book.`3 /\
  nth dummy_packet book.`3 id.`3 = (p,m).
proof.
rewrite /lookup_delivery /=.
case (id.`1 = sid /\ id.`2 = h /\ book.`1 = h /\ 0 <= id.`3 /\
      id.`3 < size book.`3 /\ recipient book id.`3 = p) =>
  [ [s [height [book_h [nonnegative [bound addr]]]]] | ] //=.
move=> hm; rewrite s height book_h nonnegative bound /=.
move: addr hm; rewrite /recipient.
by case: (nth dummy_packet book.`3 id.`3) => to payload /= -> ->.
qed.

lemma lookup_delivery_complete sid h p (book : channel_book) (id : delivery_id) m :
  id.`1 = sid => id.`2 = h => book.`1 = h =>
  0 <= id.`3 < size book.`3 =>
  nth dummy_packet book.`3 id.`3 = (p,m) =>
  lookup_delivery sid h p book id = Some m.
proof. by move=> same ht bh [ge lt] selected; rewrite /lookup_delivery /recipient /= same ht bh ge lt selected. qed.

lemma foreign_id_rejected sid h p book (id : delivery_id) :
  id.`1 <> sid \/ id.`2 <> h => lookup_delivery sid h p book id = None.
proof.
move=> bad; rewrite /lookup_delivery /=.
case (id.`1 = sid /\ id.`2 = h /\ book.`1 = h /\ 0 <= id.`3 /\
      id.`3 < size book.`3 /\ recipient book id.`3 = p) => [[s [height _]]|] //=.
by move: bad; rewrite s height.
qed.

lemma wrong_recipient_rejected sid h p book (id : delivery_id) :
  recipient book id.`3 <> p => lookup_delivery sid h p book id = None.
proof.
move=> bad; rewrite /lookup_delivery /=.
case (id.`1 = sid /\ id.`2 = h /\ book.`1 = h /\ 0 <= id.`3 /\
      id.`3 < size book.`3 /\ recipient book id.`3 = p) =>
  [[_ [_ [_ [_ [_ addr]]]]]|] //=.
qed.

lemma append_keeps_old sid h p book fresh id m :
  lookup_delivery sid h p book id = Some m =>
  lookup_delivery sid h p (append_records sid book fresh).`1 id = Some m.
proof.
move/lookup_delivery_sound=> [s [height [book_h [nonnegative [bound selected]]]]].
apply lookup_delivery_complete => //.
- split => //; rewrite /append_records /= size_cat.
  have ext : size book.`3 <= size book.`3 + size fresh by rewrite ler_addl size_ge0.
  move=> _; exact (ltr_le_trans _ _ _ bound ext).
by rewrite /append_records /= nth_cat bound selected.
qed.

lemma fresh_delivery_resolves sid (book : channel_book) fresh n :
  0 <= n < size fresh =>
  let rec = nth dummy_packet fresh n in
  lookup_delivery sid book.`1 rec.`1 (append_records sid book fresh).`1
    (sid,book.`1,size book.`3+n) = Some rec.`2.
proof.
move=> [ge lt] rec.
apply lookup_delivery_complete => //=.
- rewrite /append_records /= size_cat.
  split; first exact (addr_ge0 _ _ (size_ge0 book.`3) ge).
  by rewrite ltr_add2l.
rewrite /append_records /= nth_cat.
have not_old : !(size book.`3 + n < size book.`3).
- by rewrite ltrNge ler_addl.
rewrite not_old /=.
have index : size book.`3 + n - size book.`3 = n by ring.
by rewrite index /rec; case: (nth dummy_packet fresh n).
qed.

lemma attached_number sid h offset records n (witness : envelope) :
  0 <= n < size records =>
  nth witness (attach sid h offset records) n =
    ((sid,h,offset+n),nth dummy_packet records n).
proof. by move=> bound; rewrite /attach (nth_mapi dummy_packet) //=. qed.

lemma append_book_size sid book fresh :
  size (append_records sid book fresh).`1.`3 = size book.`3 + size fresh.
proof. by rewrite /append_records /= size_cat. qed.

lemma fanout_cost sid book m :
  size (emit_publication sid book m).`1.`3 = size book.`3 + size book.`2.
proof. by rewrite /emit_publication append_book_size size_map. qed.

lemma known_forward_preserves_packet book sid h holder target id m :
  lookup_delivery sid h holder book id = Some m =>
  id.`3 \in book.`4 => target \in book.`2 =>
  forward book sid h holder target id = append_records sid book [(target,m)].
proof. by move=> found delivered intended; rewrite /forward found delivered intended /=. qed.

lemma unknown_forward_rejected (book : channel_book) sid h holder target (id : delivery_id) :
  !(id.`3 \in book.`4) => forward book sid h holder target id = (book,Denied).
proof.
move=> not_delivered; rewrite /forward.
case (id.`3 \in book.`4) => yes //.
qed.

lemma forward_announcement_sound (book : channel_book) sid h holder target
    (id : delivery_id) records :
  (forward book sid h holder target id).`2 = Announced records =>
  exists m, lookup_delivery sid h holder book id = Some m /\
    id.`3 \in book.`4 /\ target \in book.`2 /\
    records = attach sid book.`1 (size book.`3) [(target,m)].
proof.
rewrite /forward /=.
case _: (lookup_delivery sid h holder book id) => [|m] found //=.
case (id.`3 \in book.`4) => hd /=; last by rewrite /=.
case (target \in book.`2) => ht /=; last by rewrite /=.
rewrite /append_records /= => same.
exists m; by rewrite -same.
qed.

lemma reject_payload_override books sid source p m :
  schedule_request books (Activate sid (DeliverFrom source p m)) = None.
proof. done. qed.

lemma drive_delivery_cannot_bypass c history sid now book p m :
  plan c history sid now book (Drive (Deliver p m)) = (None,book,rejected).
proof. done. qed.

lemma resolved_request_has_packet books sid h p id g :
  schedule_request books (DeliverId sid h p id) = Some g =>
  exists book m, books sid = Some book /\ lookup_delivery sid h p book id = Some m /\
    g = SchedulerInput (InSession sid (DeliverFrom sid p m)).
proof.
rewrite /=; case _: (books sid) => [|book] known //=.
case _: (lookup_delivery sid h p book id) => [|m] found //=.
move=> eq; exists book m.
by rewrite found -eq.
qed.

(* A rejected outer command or a pure forwarding action leaves the core
   state unchanged. Valid ID delivery becomes the corresponding shared-clock
   command and uses its resulting state exactly. *)
lemma address_projection ['a] (core : 'a global_state -> global_command -> 'a global_state * shared_notice)
    (s : 'a addressed_state) x :
  (addressed_step core s x).`1.`1 =
    (if underlying s.`2 x = None then s.`1
     else (core s.`1 (oget (underlying s.`2 x))).`1).
proof. by rewrite /addressed_step /=; case (underlying s.`2 x = None) => /=. qed.

(* Resolve the same concrete execution as it unfolds: a handle's meaning
   comes from already-emitted records, so it cannot be erased in isolation. *)
op resolved_trace ['a]
    (core : 'a global_state -> global_command -> 'a global_state * shared_notice)
    (s : 'a addressed_state) (inputs : address_input list) : global_command list =
  with inputs = [] => []
  with inputs = x :: xs =>
    let next = (addressed_step core s x).`1 in
    let rest = resolved_trace core next xs in
    if underlying s.`2 x = None then rest else oget (underlying s.`2 x) :: rest.

lemma addressed_trace_projects ['a]
    (core : 'a global_state -> global_command -> 'a global_state * shared_notice)
    (s : 'a addressed_state) inputs :
  (foldl (fun st cmd => (addressed_step core st cmd).`1) s inputs).`1 =
  foldl (fun st cmd => (core st cmd).`1) s.`1 (resolved_trace core s inputs).
proof.
elim: inputs s => [|x xs ih] s //=.
rewrite ih address_projection.
by case (underlying s.`2 x = None) => /=.
qed.

op addressed_interact ['a]
    (step : 'a addressed_state -> address_input -> 'a addressed_state * address_notice)
    (policy : address_notice list -> address_input option) (s : 'a addressed_state * address_notice list) =
  let x = policy s.`2 in
  if x = None then s
  else let y = step s.`1 (oget x) in (y.`1,rcons s.`2 y.`2).

op addressed_experiment ['a]
    (step : 'a addressed_state -> address_input -> 'a addressed_state * address_notice)
    (policy : address_notice list -> address_input option) budget =
  (iter budget (addressed_interact step policy) (addressed_empty,[])).`2.

lemma addressed_experiment_equivalence policy budget :
  0 <= budget =>
  addressed_experiment addressed_real policy budget = addressed_experiment addressed_ideal policy budget.
proof.
move=> bound.
have pair : forall n, 0 <= n => exists (s : mr_history addressed_state) view,
  legal_sessions s.`1 /\
  iter n (addressed_interact addressed_real policy) (addressed_empty,[]) = (lift_addressed s,view) /\
  iter n (addressed_interact addressed_ideal policy) (addressed_empty,[]) = (s,view).
- elim/intind => [|n hn ih].
  + exists addressed_empty []; by rewrite !iter0 // addressed_start_pair /addressed_empty /= initial_legal.
  case: ih => s view [legal [real_eq ideal_eq]].
  rewrite !iterS // real_eq ideal_eq /addressed_interact /=.
  case (policy view = None) => stop /=; first by exists s view.
  pose x := oget (policy view).
  case: (addressed_step_pair s x legal) => paired next_ok.
  exists (addressed_ideal s x).`1 (rcons view (addressed_ideal s x).`2).
  by rewrite -/x paired /= next_ok.
case: (pair budget bound) => s view [_ [real_eq ideal_eq]].
by rewrite /addressed_experiment real_eq ideal_eq.
qed.

op addressed_gexec ['a 'w]
    (step : 'w addressed_state -> address_input -> 'w addressed_state * address_notice)
    (coins : 'a distr) (policy : 'a -> address_notice list -> address_input option)
    (output : 'a -> address_notice list -> bool) budget : bool distr =
  dmap coins (fun tape => output tape (addressed_experiment step (policy tape) budget)).

lemma addressed_gexec_probability ['a] (coins : 'a distr) policy output budget :
  0 <= budget =>
  mu1 (addressed_gexec addressed_real coins policy output budget) true =
  mu1 (addressed_gexec addressed_ideal coins policy output budget) true.
proof.
move=> bound.
have -> : addressed_gexec addressed_real coins policy output budget =
          addressed_gexec addressed_ideal coins policy output budget.
- rewrite /addressed_gexec; apply eq_dmap=> tape.
  by rewrite (addressed_experiment_equivalence (policy tape) budget bound).
done.
qed.

op addressed_decision (out : address_notice) =
  with out = Wrapped n => decision_output n
  with out = Denied => false
  with out = Announced _ => false.
