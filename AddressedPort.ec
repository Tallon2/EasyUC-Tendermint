require import AllCore List UCBasicTypes AddressedGExec.

type bindings = (port * application_port) list.

op port_binding (table : bindings) (sender : port) sid h : application_port option =
  with table = [] => None
  with table = row :: rest =>
    if row.`1 = sender /\ row.`2.`1 = sid /\ row.`2.`2 = h then Some row.`2
    else port_binding rest sender sid h.

op add_binding (table : bindings) (authority sender target : port) (scope : application_port) =
  if sender = authority /\ port_binding table target scope.`1 scope.`2 = None then
    Some ((target,scope) :: table)
  else None.

op submit_for (table : bindings) sender sid h v =
  omap (fun scope => SubmitFrom scope sid h v) (port_binding table sender sid h).

op direct_request_allowed (authority sender : port) (cmd : address_env) =
  with cmd = SubmitFrom _ _ _ _ => false
  with cmd = OpenPolicy _ _ _ _ => sender = authority
  with cmd = AdvanceReference => sender = authority
  with cmd = _ => true.

lemma registration_requires_authority table authority sender target scope :
  sender <> authority => add_binding table authority sender target scope = None.
proof. by rewrite /add_binding; case (sender = authority). qed.

lemma empty_binding table sender sid h v :
  port_binding table sender sid h = None => submit_for table sender sid h v = None.
proof. by rewrite /submit_for => ->. qed.

lemma payload_cannot_claim_owner authority sender caller sid h v :
  !direct_request_allowed authority sender (SubmitFrom caller sid h v).
proof. done. qed.

lemma binding_provenance (table : bindings) sender sid h (scope : application_port) :
  port_binding table sender sid h = Some scope =>
  (sender,scope) \in table /\ scope.`1 = sid /\ scope.`2 = h.
proof.
elim: table => [|[actual registered] rest ih] //=.
case (actual = sender /\ registered.`1 = sid /\ registered.`2 = h) => found /=.
- case: found => -> [same_sid same_height].
  by move=> <-; rewrite same_sid same_height.
move=> lookup; case: (ih lookup) => in_rest [same_sid same_height].
by rewrite in_rest same_sid same_height orbT.
qed.

lemma register_empty authority target scope :
  add_binding [] authority authority target scope = Some [(target,scope)].
proof. by rewrite /add_binding /=. qed.

lemma submit_empty sender sid h v :
  submit_for [] sender sid h v = None.
proof. done. qed.

lemma submit_single_exact sender sid h p v :
  submit_for [(sender,(sid,h,p))] sender sid h v = Some (SubmitFrom (sid,h,p) sid h v).
proof. by rewrite /submit_for /=. qed.

lemma submit_single_other_height sender sid h other p v :
  other <> h => submit_for [(sender,(sid,h,p))] sender sid other v = None.
proof. rewrite /submit_for /=; by case (h = other) => // ->. qed.

lemma raw_owner_not_allowed authority sender caller sid h v :
  direct_request_allowed authority sender (SubmitFrom caller sid h v) = false.
proof. done. qed.

hint rewrite binding_admin : registration_requires_authority register_empty.
hint rewrite binding_lookup : submit_empty submit_single_exact submit_single_other_height raw_owner_not_allowed.
