(* Canonical printing: object keys sorted, recursively, so equal parsed
   values print to the same bytes (digests are computed over this form). *)
From RocqCandy Require Import All.
From RocqJSON Require Import JSON.
From Stdlib Require Import Sorting.Permutation Sorting.Sorted.

Open Scope string_scope.

Definition key_le (p q : string * JSON) : Prop := String.leb (fst p) (fst q) = true.

Fixpoint insert_by_key (p : string * JSON) (m : Map string JSON) : Map string JSON :=
  match m with
  | [] => [p]
  | q :: m' => if String.leb (fst p) (fst q) then p :: m else q :: insert_by_key p m'
  end.

Fixpoint sort_by_key (m : Map string JSON) : Map string JSON :=
  match m with
  | [] => []
  | p :: m' => insert_by_key p (sort_by_key m')
  end.

Fixpoint JSON_canonicalize (js : JSON) : JSON :=
  match js with
  | JSON_Object m =>
      JSON_Object (sort_by_key (map (fun p => (fst p, JSON_canonicalize (snd p))) m))
  | JSON_Array l => JSON_Array (map JSON_canonicalize l)
  | _ => js
  end.

(** Sorting keeps every pair. *)
Lemma insert_by_key_perm : forall p m, Permutation (insert_by_key p m) (p :: m).
Proof.
  induction m; simpl; intros.
  - apply Permutation_refl.
  - destruct (String.leb (fst p) (fst a)).
    + apply Permutation_refl.
    + eapply perm_trans > [ eapply perm_skip; eapply IHm | eapply perm_swap ].
Qed.

Lemma sort_by_key_perm : forall m, Permutation (sort_by_key m) m.
Proof.
  induction m; simpl.
  - apply Permutation_refl.
  - eapply perm_trans > [ eapply insert_by_key_perm | eapply perm_skip; eapply IHm ].
Qed.

(** Sorting sorts. *)
Lemma insert_by_key_hdrel : forall a p m,
  HdRel key_le a m -> key_le a p -> HdRel key_le a (insert_by_key p m).
Proof.
  intros a p m Hhd Hle; destruct m; simpl.
  - constructor; exact Hle.
  - destruct (String.leb (fst p) (fst p0)).
    + constructor; exact Hle.
    + inversion Hhd; subst; constructor; assumption.
Qed.

Lemma insert_by_key_sorted : forall p m, Sorted key_le m -> Sorted key_le (insert_by_key p m).
Proof.
  induction m; intros Hs; simpl.
  - repeat constructor.
  - inversion Hs; subst.
    destruct (String.leb (fst p) (fst a)) eqn:Hle.
    + constructor > [ exact Hs | constructor; exact Hle ].
    + constructor > [ eapply IHm; assumption | ].
      eapply insert_by_key_hdrel > [ assumption | ].
      unfold key_le.
      destruct (String.leb_total (fst a) (fst p)) > [ assumption | congruence ].
Qed.

Lemma sort_by_key_sorted : forall m, Sorted key_le (sort_by_key m).
Proof.
  (induction m; simpl) > [ constructor | eapply insert_by_key_sorted; assumption ].
Qed.

(** Sorting is the identity on sorted input, so canonicalizing is idempotent. *)
Lemma insert_by_key_head : forall p m,
  HdRel key_le p m -> insert_by_key p m = p :: m.
Proof.
  intros p m Hhd; (destruct m; simpl) > [ reflexivity | ].
  inversion Hhd; subst; unfold key_le in *.
  rewrite H0; reflexivity.
Qed.

Lemma sort_by_key_sorted_id : forall m, Sorted key_le m -> sort_by_key m = m.
Proof.
  (induction m; intros Hs; simpl) > [ reflexivity | ].
  inversion Hs; subst.
  rewrite IHm > [ | assumption ].
  eapply insert_by_key_head; assumption.
Qed.

Lemma sort_by_key_idem : forall m, sort_by_key (sort_by_key m) = sort_by_key m.
Proof.
  intros; eapply sort_by_key_sorted_id; eapply sort_by_key_sorted.
Qed.

(* A key-preserving map commutes with sorting. *)
Lemma map_insert_by_key : forall (f : string * JSON -> string * JSON),
  (forall p, fst (f p) = fst p) ->
  forall p m, map f (insert_by_key p m) = insert_by_key (f p) (map f m).
Proof.
  intros f Hf p m; (induction m; simpl) > [ reflexivity | ].
  rewrite Hf, Hf.
  destruct (String.leb (fst p) (fst a)) > [ reflexivity | ].
  simpl; rewrite IHm; reflexivity.
Qed.

Lemma map_sort_by_key : forall (f : string * JSON -> string * JSON),
  (forall p, fst (f p) = fst p) ->
  forall m, map f (sort_by_key m) = sort_by_key (map f m).
Proof.
  intros f Hf m; (induction m; simpl) > [ reflexivity | ].
  rewrite map_insert_by_key > [ | assumption ].
  rewrite IHm; reflexivity.
Qed.

Theorem JSON_canonicalize_idem : forall js,
  JSON_canonicalize (JSON_canonicalize js) = JSON_canonicalize js.
Proof.
  induction js using JSON_ind_better; simpl; try reflexivity.
  - (* object *)
    f_equal.
    rewrite map_sort_by_key > [ | intros; reflexivity ].
    rewrite map_map.
    rewrite sort_by_key_idem.
    f_equal.
    eapply map_ext_in; intros p Hin; simpl.
    rewrite H > [ reflexivity | ].
    eapply in_map with (f := snd) in Hin; exact Hin.
  - (* array *)
    f_equal.
    rewrite map_map.
    eapply map_ext_in; intros; eapply H; assumption.
Qed.

(* The bytes a digest of a Jsonifiable value is over. *)
Definition canonical_string {A} `{Jsonifiable A} (x : A) : string :=
  to_string (JSON_canonicalize (to_JSON x)).

Close Scope string_scope.
