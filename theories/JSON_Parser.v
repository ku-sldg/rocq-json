(* Verified JSON parser. json_from_string inverts JSON_to_string, with the
   kernel-checked round-trip theorem json_canonical:
       forall j, json_from_string (JSON_to_string j) = res j.
   This replaces the former admitted parser and the round-trip axiom that used
   to live in JSON_Axioms.v. *)
From RocqJSON Require Import JSON_Type JSON_Stringification.
From RocqCandy Require Import All.
From Stdlib Require Import String Ascii Arith Bool.
Local Open Scope string_scope.
Set Default Proof Mode "Classic".
Import Nat_Stringification.

Definition chr (n:nat) : ascii := ascii_of_nat n.
Definition isc (c:ascii) (n:nat) : bool := Ascii.eqb c (chr n).
(* codes: 91 lbrack, 93 rbrack, 123 lbrace, 125 rbrace, 32 space, 44 comma, 58 colon, 34 dquote *)

(* ============================ string leaf ============================ *)
Fixpoint read_str_body (input : string) : option (string * string) :=
  match input with
  | EmptyString => None
  | String c rest =>
    if Ascii.eqb c json_quote then Some (EmptyString, rest)
    else if Ascii.eqb c json_bslash then
      match rest with
      | String c2 rest2 =>
          match read_str_body rest2 with Some (s,r) => Some (String c2 s, r) | None => None end
      | EmptyString => None end
    else match read_str_body rest with Some (s,r) => Some (String c s, r) | None => None end
  end.

Definition parse_string_lit (input : string) : option (string * string) :=
  match input with
  | String c rest => if Ascii.eqb c json_quote then read_str_body rest else None
  | EmptyString => None end.

Local Opaque json_quote json_bslash.

Lemma eqb_q_q   : Ascii.eqb json_quote  json_quote  = true.  Proof. reflexivity. Qed.
Lemma eqb_bs_bs : Ascii.eqb json_bslash json_bslash = true.  Proof. reflexivity. Qed.
Lemma eqb_bs_q  : Ascii.eqb json_bslash json_quote  = false. Proof. reflexivity. Qed.

Lemma json_escape_cons : forall c s,
  json_escape (String c s) = json_escape_char c ++ json_escape s.
Proof. reflexivity. Qed.

Lemma read_str_body_escape : forall s rest,
  read_str_body (json_escape s ++ String json_quote rest) = Some (s, rest).
Proof.
  induction s as [| c s' IH]; intros rest.
  - simpl. rewrite eqb_q_q. reflexivity.
  - rewrite json_escape_cons. unfold json_escape_char.
    destruct (Ascii.eqb c json_quote) eqn:Eq.
    + apply Ascii.eqb_eq in Eq; subst c.
      simpl. rewrite eqb_bs_q, eqb_bs_bs, IH. reflexivity.
    + destruct (Ascii.eqb c json_bslash) eqn:Eq2.
      * apply Ascii.eqb_eq in Eq2; subst c.
        simpl. rewrite eqb_bs_q, eqb_bs_bs, IH. reflexivity.
      * simpl. rewrite Eq, Eq2, IH. reflexivity.
Qed.

Lemma JSON_to_string_String : forall s,
  JSON_to_string (JSON_String s) = String json_quote (json_escape s ++ String json_quote "").
Proof. intro s. reflexivity. Qed.

Lemma str_app_assoc : forall a b c : string, (a ++ b) ++ c = a ++ (b ++ c).
Proof. induction a as [| x a IH]; intros; simpl; [reflexivity | now rewrite IH]. Qed.

Lemma parse_string_lit_correct : forall s rest,
  parse_string_lit (JSON_to_string (JSON_String s) ++ rest) = Some (s, rest).
Proof.
  intros s rest. rewrite JSON_to_string_String. unfold parse_string_lit.
  simpl. rewrite eqb_q_q. rewrite str_app_assoc. apply read_str_body_escape.
Qed.

(* ============================ bool leaf ============================ *)
Lemma ascii_eqb_refl : forall c, Ascii.eqb c c = true.
Proof. intro c. apply Ascii.eqb_eq. reflexivity. Qed.

Fixpoint strip_prefix (p input : string) : option string :=
  match p, input with
  | EmptyString, _ => Some input
  | String pc p', String ic i' => if Ascii.eqb pc ic then strip_prefix p' i' else None
  | String _ _, EmptyString => None end.

Lemma strip_prefix_correct : forall p rest, strip_prefix p (p ++ rest) = Some rest.
Proof.
  induction p as [| pc p' IH]; intros rest.
  - reflexivity.
  - simpl. rewrite ascii_eqb_refl. apply IH.
Qed.

Definition parse_bool_lit (input : string) : option (bool * string) :=
  match strip_prefix "true" input with
  | Some r => Some (true, r)
  | None => match strip_prefix "false" input with Some r => Some (false, r) | None => None end end.

Lemma parse_bool_lit_correct : forall b rest,
  parse_bool_lit (JSON_to_string (JSON_Boolean b) ++ rest) = Some (b, rest).
Proof. intros b rest. destruct b; cbn; reflexivity. Qed.

(* ============================ nat leaf ============================ *)
Definition is_digit (c : ascii) : bool := andb (Nat.leb 48 (nat_of_ascii c)) (Nat.leb (nat_of_ascii c) 57).

Lemma digit_lt10 : forall n (HN : lt_sprop n 10), is_digit (nat_lt_10_to_ascii n HN) = true.
Proof.
  intros n HN.
  do 10 (destruct n as [|n]; [reflexivity|]).
  exfalso. apply (nat_lts_10_proof _ n HN). reflexivity.
Qed.

Fixpoint all_digits (s : string) : bool :=
  match s with EmptyString => true | String c r => andb (is_digit c) (all_digits r) end.

Lemma all_digits_app : forall a b, all_digits (a ++ b) = andb (all_digits a) (all_digits b).
Proof. induction a as [| c a IH]; intros b; simpl; [reflexivity | rewrite IH; now rewrite andb_assoc]. Qed.

Lemma nat_to_string_all_digits : forall n, all_digits (nat_to_string n) = true.
Proof.
  intro n. revert n. apply (well_founded_ind PeanoNat.Nat.lt_wf_0); intros n IH.
  rewrite nat_to_string_eq.
  destruct (nat_lts_dec n 10) as [[H] | nb].
  - simpl. rewrite digit_lt10. reflexivity.
  - rewrite all_digits_app.
    rewrite (IH _ (n_div_10_lt_n n nb)). rewrite (IH _ (n_mod_10_lt_spec n nb)). reflexivity.
Qed.

Fixpoint read_digits (input : string) : string * string :=
  match input with
  | EmptyString => (EmptyString, EmptyString)
  | String c rest => if is_digit c then let '(d,r) := read_digits rest in (String c d, r) else (EmptyString, input) end.

Definition stops (rest : string) : bool :=
  match rest with EmptyString => true | String c _ => negb (is_digit c) end.

Lemma read_digits_app : forall d rest,
  all_digits d = true -> stops rest = true -> read_digits (d ++ rest) = (d, rest).
Proof.
  induction d as [| c d' IH]; intros rest Hd Hs.
  - simpl. destruct rest as [| rc rr]; [reflexivity|].
    simpl in Hs. destruct (is_digit rc) eqn:E; simpl in Hs; [discriminate|].
    simpl. rewrite E. reflexivity.
  - simpl in Hd. apply andb_prop in Hd as [Hc Hd'].
    simpl. rewrite Hc. rewrite (IH rest Hd' Hs). reflexivity.
Qed.

Definition parse_nat_lit (input : string) : option (nat * string) :=
  let '(digits, rest) := read_digits input in
  match string_to_nat digits with res n => Some (n, rest) | err _ => None end.

Lemma parse_nat_lit_correct : forall n rest,
  stops rest = true -> parse_nat_lit (nat_to_string n ++ rest) = Some (n, rest).
Proof.
  intros n rest Hs. unfold parse_nat_lit.
  rewrite (read_digits_app (nat_to_string n) rest (nat_to_string_all_digits n) Hs).
  rewrite nat_to_string_from_string. reflexivity.
Qed.

(* ============================ recursive driver ============================ *)
Definition colon_space : string := String (chr 58) (String (chr 32) EmptyString).

Fixpoint parse_value (fuel:nat) (input:string) {struct fuel} : option (JSON * string) :=
  match fuel with
  | 0 => None
  | S f =>
    match input with
    | EmptyString => None
    | String c rest =>
      if isc c 91 then parse_elems f rest
      else if isc c 123 then
        match rest with String sp r2 => if isc sp 32 then parse_entries f r2 else None | _ => None end
      else if Ascii.eqb c json_quote then
        match read_str_body rest with Some (s,r) => Some (JSON_String s, r) | None => None end
      else match parse_bool_lit input with
           | Some (b,r) => Some (JSON_Boolean b, r)
           | None => match parse_nat_lit input with Some (n,r) => Some (JSON_Nat n, r) | None => None end
           end
    end
  end
with parse_elems (fuel:nat) (input:string) {struct fuel} : option (JSON * string) :=
  match fuel with
  | 0 => None
  | S f =>
    match input with
    | EmptyString => None
    | String c r0 =>
      if isc c 93 then Some (JSON_Array nil, r0)
      else match parse_value f input with
           | Some (v, rem) =>
             match rem with
             | String c2 r2 =>
               if isc c2 93 then Some (JSON_Array (v :: nil), r2)
               else if isc c2 44 then
                 match r2 with
                 | String c3 r3 => if isc c3 32 then
                     match parse_elems f r3 with
                     | Some (JSON_Array vs, r4) => Some (JSON_Array (v :: vs), r4)
                     | _ => None end
                   else None
                 | _ => None end
               else None
             | _ => None end
           | None => None end
    end
  end
with parse_entries (fuel:nat) (input:string) {struct fuel} : option (JSON * string) :=
  match fuel with
  | 0 => None
  | S f =>
    match input with
    | EmptyString => None
    | String c r0 =>
      if isc c 32 then
        match r0 with String c1 r1 => if isc c1 125 then Some (JSON_Object nil, r1) else None | _ => None end
      else if Ascii.eqb c json_quote then
        match parse_string_lit input with
        | Some (k, rem) =>
          match strip_prefix colon_space rem with
          | Some rem2 =>
            match parse_value f rem2 with
            | Some (v, rem3) =>
              match rem3 with
              | String c3 r3 =>
                if isc c3 44 then
                  match r3 with
                  | String c4 r4 => if isc c4 32 then
                      match parse_entries f r4 with
                      | Some (JSON_Object es, r5) => Some (JSON_Object ((k,v) :: es), r5)
                      | _ => None end
                    else None
                  | _ => None end
                else if isc c3 32 then
                  match r3 with String c4 r4 => if isc c4 125 then Some (JSON_Object ((k,v) :: nil), r4) else None | _ => None end
                else None
              | _ => None end
            | None => None end
          | None => None end
        | None => None end
      else None
    end
  end.

Definition json_from_string (s : string) : Result JSON string :=
  match parse_value (S (String.length s)) s with
  | Some (j, EmptyString) => res j
  | _ => err "JSON parse error"
  end.

(* ===== operational validation of the driver (string/bool leaves; nat_to_string
   uses well-founded Fix and does not reduce under vm_compute, but its leaf is
   proven above via nat_to_string_from_string). ===== *)
Definition rt (j : JSON) : Result JSON string := json_from_string (JSON_to_string j).

Example rt_bool  : rt (JSON_Boolean true) = res (JSON_Boolean true). Proof. vm_compute. reflexivity. Qed.
Example rt_str   : rt (JSON_String "hello") = res (JSON_String "hello"). Proof. vm_compute. reflexivity. Qed.
Example rt_strq  : rt (JSON_String "a""b\c") = res (JSON_String "a""b\c"). Proof. vm_compute. reflexivity. Qed.
Example rt_arr0  : rt (JSON_Array nil) = res (JSON_Array nil). Proof. vm_compute. reflexivity. Qed.
Example rt_arr   : rt (JSON_Array (JSON_String "a" :: JSON_Boolean true :: JSON_String "c" :: nil))
                 = res (JSON_Array (JSON_String "a" :: JSON_Boolean true :: JSON_String "c" :: nil)).
Proof. vm_compute. reflexivity. Qed.
Example rt_obj0  : rt (JSON_Object nil) = res (JSON_Object nil). Proof. vm_compute. reflexivity. Qed.
Example rt_nest  : rt (JSON_Object (("xs", JSON_Array (JSON_String "p" :: JSON_String "y" :: nil))
                                    :: ("o", JSON_Object (("k", JSON_Boolean false) :: nil)) :: nil))
                 = res (JSON_Object (("xs", JSON_Array (JSON_String "p" :: JSON_String "y" :: nil))
                                    :: ("o", JSON_Object (("k", JSON_Boolean false) :: nil)) :: nil)).
Proof. vm_compute. reflexivity. Qed.


(* ===================== capstone: general round-trip ===================== *)
From Stdlib Require Import Lia.

(* String.concat cons behavior (validate by reflexivity) *)
Example concat_nil  : String.concat ", " (@nil string) = "". Proof. reflexivity. Qed.
Example concat_one  : forall a, String.concat ", " (a :: nil) = a. Proof. reflexivity. Qed.
Example concat_cons2 : forall a b l,
  String.concat ", " (a :: b :: l) = a ++ ", " ++ String.concat ", " (b :: l).
Proof. reflexivity. Qed.

(* ascii/digit helpers *)
Lemma is_digit_bounds : forall c, is_digit c = true -> 48 <= nat_of_ascii c <= 57.
Proof. intros c H. unfold is_digit in H. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1; apply Nat.leb_le in H2; lia. Qed.

Lemma isc_false_of_neq : forall c k, k < 256 -> nat_of_ascii c <> k -> isc c k = false.
Proof. intros c k Hk Hn. unfold isc, chr. apply Ascii.eqb_neq. intro Heq.
  apply Hn. rewrite Heq. apply Ascii.nat_ascii_embedding. assumption. Qed.

Lemma nat_to_string_first_digit : forall n, exists c r,
  nat_to_string n = String c r /\ is_digit c = true.
Proof.
  intro n. revert n. apply (well_founded_ind PeanoNat.Nat.lt_wf_0); intros n IH.
  rewrite nat_to_string_eq. destruct (nat_lts_dec n 10) as [[H] | nb].
  - do 2 eexists; split; [reflexivity | apply digit_lt10].
  - destruct (IH (Nat.div n 10) (n_div_10_lt_n n nb)) as (c & r & Hr & Hc).
    rewrite Hr. do 2 eexists; split; [simpl; reflexivity | exact Hc].
Qed.

(* every printed JSON value is non-empty and does not start with ']' (93) *)
Lemma json_first93 : forall j, exists c r,
  JSON_to_string j = String c r /\ isc c 93 = false.
Proof.
  destruct j as [m | l | s | n | b].
  - simpl; do 2 eexists; split; reflexivity.
  - simpl; do 2 eexists; split; reflexivity.
  - simpl; do 2 eexists; split; reflexivity.
  - destruct (nat_to_string_first_digit n) as (c & r & Hr & Hc).
    replace (JSON_to_string (JSON_Nat n)) with (nat_to_string n) by reflexivity.
    rewrite Hr. do 2 eexists; split; [reflexivity | ].
    apply isc_false_of_neq; [lia | apply is_digit_bounds in Hc; lia].
  - destruct b; simpl; do 2 eexists; split; reflexivity.
Qed.

Lemma len_app : forall a b, String.length (a ++ b) = String.length a + String.length b.
Proof. induction a as [| c a IH]; intro b; simpl; [reflexivity | now rewrite IH]. Qed.

(* one-step reductions past the empty-check (avoids fighting simpl in the main induction) *)
Lemma parse_elems_nonempty : forall f c X, isc c 93 = false ->
  parse_elems (S f) (String c X) =
    match parse_value f (String c X) with
    | Some (v, rem) =>
      match rem with
      | String c2 r2 =>
        if isc c2 93 then Some (JSON_Array (v :: nil), r2)
        else if isc c2 44 then
          match r2 with
          | String c3 r3 => if isc c3 32 then
              match parse_elems f r3 with
              | Some (JSON_Array vs, r4) => Some (JSON_Array (v :: vs), r4)
              | _ => None end
            else None
          | _ => None end
        else None
      | _ => None end
    | None => None end.
Proof. intros f c X H. cbn [parse_elems]. rewrite H. reflexivity. Qed.

Lemma parse_entries_entry : forall f X,
  parse_entries (S f) (String json_quote X) =
    match parse_string_lit (String json_quote X) with
    | Some (k, rem) =>
      match strip_prefix colon_space rem with
      | Some rem2 =>
        match parse_value f rem2 with
        | Some (v, rem3) =>
          match rem3 with
          | String c3 r3 =>
            if isc c3 44 then
              match r3 with
              | String c4 r4 => if isc c4 32 then
                  match parse_entries f r4 with
                  | Some (JSON_Object es, r5) => Some (JSON_Object ((k,v) :: es), r5)
                  | _ => None end
                else None
              | _ => None end
            else if isc c3 32 then
              match r3 with String c4 r4 => if isc c4 125 then Some (JSON_Object ((k,v) :: nil), r4) else None | _ => None end
            else None
          | _ => None end
        | None => None end
      | None => None end
    | None => None end.
Proof. intros f X. cbn [parse_entries].
  assert (isc json_quote 32 = false) as Hq by reflexivity.
  rewrite Hq, eqb_q_q. reflexivity. Qed.

(* reduce parse_elems on (print v ++ tail) into the post-value match, keeping
   the argument in print-form so the element IH applies directly *)
Lemma parse_elems_value : forall f v tail,
  parse_elems (S f) (JSON_to_string v ++ tail) =
    match parse_value f (JSON_to_string v ++ tail) with
    | Some (v0, rem) =>
      match rem with
      | String c2 r2 =>
        if isc c2 93 then Some (JSON_Array (v0 :: nil), r2)
        else if isc c2 44 then
          match r2 with
          | String c3 r3 => if isc c3 32 then
              match parse_elems f r3 with
              | Some (JSON_Array vs, r4) => Some (JSON_Array (v0 :: vs), r4)
              | _ => None end
            else None
          | _ => None end
        else None
      | _ => None end
    | None => None end.
Proof.
  intros f v tail. destruct (json_first93 v) as (c0 & r0 & Hv & Hc0).
  rewrite Hv. change ((String c0 r0) ++ tail) with (String c0 (r0 ++ tail)).
  rewrite (parse_elems_nonempty f c0 (r0 ++ tail) Hc0). reflexivity.
Qed.

(* keep String.concat from unfolding under simpl so the recursive argument is
   preserved while the separator/terminator isc-checks reduce *)
Local Opaque String.concat.

(* the array-elements list lemma; per-element correctness supplied as hypothesis *)
Lemma pe_correct : forall l fuel rest,
  (forall v, In v l -> forall f' r', String.length (JSON_to_string v) < f' ->
      stops r' = true -> parse_value f' (JSON_to_string v ++ r') = Some (v, r')) ->
  String.length (String.concat ", " (map JSON_to_string l) ++ "]") < fuel ->
  parse_elems fuel (String.concat ", " (map JSON_to_string l) ++ "]" ++ rest) = Some (JSON_Array l, rest).
Proof.
  induction l as [| v vs IHvs]; intros fuel rest Hpv Hlen.
  - destruct fuel as [| f]; cbn in Hlen; [lia|]. cbn. reflexivity.
  - destruct vs as [| v2 vs'].
    + (* singleton [v] *)
      cbn [map] in Hlen |- *. rewrite concat_one in Hlen |- *.
      rewrite len_app in Hlen; cbn in Hlen.
      destruct fuel as [| f]; [lia|].
      rewrite (parse_elems_value f v ("]" ++ rest)).
      rewrite (Hpv v (or_introl eq_refl) f ("]" ++ rest)) by (first [reflexivity | lia]).
      cbn. reflexivity.
    + (* v :: v2 :: vs' *)
      cbn [map] in Hlen |- *. rewrite concat_cons2 in Hlen |- *.
      repeat rewrite len_app in Hlen; cbn in Hlen.
      destruct fuel as [| f]; [lia|].
      repeat rewrite str_app_assoc.
      rewrite (parse_elems_value f v
                 (", " ++ String.concat ", " (JSON_to_string v2 :: map JSON_to_string vs') ++ "]" ++ rest)).
      rewrite (Hpv v (or_introl eq_refl) f
                 (", " ++ String.concat ", " (JSON_to_string v2 :: map JSON_to_string vs') ++ "]" ++ rest)) by (first [reflexivity | lia]).
      assert (Helen : String.length (String.concat ", " (map JSON_to_string (v2 :: vs')) ++ "]") < f).
      { cbn [map]. rewrite len_app. cbn [String.length]. lia. }
      pose proof (IHvs f rest (fun w Hw => Hpv w (or_intror Hw)) Helen) as HIH.
      cbn [map] in HIH. simpl in HIH |- *. rewrite HIH. reflexivity.
Qed.

(* the printer's object entry equals key-as-JSON-string ++ ": " ++ value *)
Lemma entry_eq : forall k v,
  """" ++ json_escape k ++ """: " ++ JSON_to_string v
  = JSON_to_string (JSON_String k) ++ colon_space ++ JSON_to_string v.
Proof.
  intros k v.
  replace (JSON_to_string (JSON_String k)) with ("""" ++ json_escape k ++ """") by reflexivity.
  unfold colon_space. repeat rewrite str_app_assoc. reflexivity.
Qed.

(* reduce parse_entries on one entry, keeping key/value in print-form *)
Lemma parse_entries_step : forall f k v tail,
  parse_entries (S f) (JSON_to_string (JSON_String k) ++ colon_space ++ JSON_to_string v ++ tail) =
    match parse_value f (JSON_to_string v ++ tail) with
    | Some (v0, rem3) =>
      match rem3 with
      | String c3 r3 =>
        if isc c3 44 then
          match r3 with String c4 r4 => if isc c4 32 then
              match parse_entries f r4 with Some (JSON_Object es, r5) => Some (JSON_Object ((k, v0) :: es), r5) | _ => None end
            else None | _ => None end
        else if isc c3 32 then
          match r3 with String c4 r4 => if isc c4 125 then Some (JSON_Object ((k, v0) :: nil), r4) else None | _ => None end
        else None
      | _ => None end
    | None => None end.
Proof.
  intros f k v tail.
  rewrite JSON_to_string_String.
  change (String json_quote (json_escape k ++ String json_quote "") ++ colon_space ++ JSON_to_string v ++ tail)
    with (String json_quote ((json_escape k ++ String json_quote "") ++ colon_space ++ JSON_to_string v ++ tail)).
  rewrite parse_entries_entry.
  change (parse_string_lit (String json_quote ((json_escape k ++ String json_quote "") ++ colon_space ++ JSON_to_string v ++ tail)))
    with (parse_string_lit (JSON_to_string (JSON_String k) ++ (colon_space ++ JSON_to_string v ++ tail))).
  rewrite (parse_string_lit_correct k (colon_space ++ JSON_to_string v ++ tail)).
  cbv iota.
  rewrite (strip_prefix_correct colon_space (JSON_to_string v ++ tail)).
  reflexivity.
Qed.

(* lia in this environment cannot relate String.length atoms directly. Strategy:
   expand all appends with len_app, compute constant string lengths via lemmas
   (NOT cbn, which would change the syntactic form of variable String.length and
   break atom-matching between hyp and goal), then abstract every remaining
   String.concat / String.length subterm to a bodyless nat var, then lia. *)
Lemma len0     : String.length "" = 0.            Proof. reflexivity. Qed.
Lemma len_dq   : String.length """" = 1.          Proof. reflexivity. Qed.
Lemma len_qcs  : String.length """: " = 3.        Proof. reflexivity. Qed.
Lemma len_cs   : String.length ", " = 2.          Proof. reflexivity. Qed.
Lemma len_sb   : String.length " }" = 2.          Proof. reflexivity. Qed.
Lemma len_rb   : String.length "]" = 1.           Proof. reflexivity. Qed.
Lemma len_ob   : String.length "[" = 1.           Proof. reflexivity. Qed.
Lemma len_obs  : String.length "{ " = 2.          Proof. reflexivity. Qed.
Lemma len_colsp : String.length colon_space = 2.  Proof. reflexivity. Qed.

Ltac len_lia :=
  repeat rewrite len_app in *;
  repeat first [ rewrite len0 in * | rewrite len_dq in * | rewrite len_qcs in *
               | rewrite len_cs in * | rewrite len_sb in * | rewrite len_rb in *
               | rewrite len_ob in * | rewrite len_obs in * | rewrite len_colsp in * ];
  repeat match goal with
         | [ H : context[String.concat ?s ?l] |- _ ] =>
             let C := fresh "Cc" in set (C := String.concat s l) in *; clearbody C
         end;
  repeat match goal with
         | [ |- context[String.length ?t] ] =>
             let A := fresh "LL" in set (A := String.length t) in *; clearbody A
         | [ H : context[String.length ?t] |- _ ] =>
             let A := fresh "LL" in set (A := String.length t) in *; clearbody A
         end;
  lia.

(* the object-entries list lemma; per-value correctness supplied as hypothesis *)
Lemma pen_correct : forall m fuel rest,
  (forall v, In v (map snd m) -> forall f' r', String.length (JSON_to_string v) < f' ->
      stops r' = true -> parse_value f' (JSON_to_string v ++ r') = Some (v, r')) ->
  String.length (String.concat ", " (map (fun p => """" ++ json_escape (fst p) ++ """: " ++ JSON_to_string (snd p)) m) ++ " }") < fuel ->
  parse_entries fuel (String.concat ", " (map (fun p => """" ++ json_escape (fst p) ++ """: " ++ JSON_to_string (snd p)) m) ++ " }" ++ rest) = Some (JSON_Object m, rest).
Proof.
  induction m as [| p ms IHms]; intros fuel rest Hpv Hlen.
  - destruct fuel as [| f]; [ exfalso; clear Hpv; len_lia | ]. cbn. reflexivity.
  - destruct p as [k v]. destruct ms as [| p2 ms'].
    + cbn [map fst snd] in Hlen |- *. rewrite (entry_eq k v) in Hlen |- *. rewrite concat_one in Hlen |- *.
      destruct fuel as [| f]; [ exfalso; clear Hpv IHms; len_lia | ].
      repeat rewrite str_app_assoc.
      rewrite (parse_entries_step f k v (" }" ++ rest)).
      rewrite (Hpv v (or_introl eq_refl) f (" }" ++ rest)) by (first [ reflexivity | (clear Hpv IHms; len_lia) ]).
      cbn. reflexivity.
    + cbn [map fst snd] in Hlen |- *. rewrite (entry_eq k v) in Hlen |- *. rewrite concat_cons2 in Hlen |- *.
      destruct fuel as [| f]; [ exfalso; clear Hpv IHms; len_lia | ].
      repeat rewrite str_app_assoc.
      rewrite (parse_entries_step f k v
                 (", " ++ String.concat ", " ((""""  ++ json_escape (fst p2) ++ """: " ++ JSON_to_string (snd p2)) :: map (fun p => """" ++ json_escape (fst p) ++ """: " ++ JSON_to_string (snd p)) ms') ++ " }" ++ rest)).
      rewrite (Hpv v (or_introl eq_refl) f
                 (", " ++ String.concat ", " ((""""  ++ json_escape (fst p2) ++ """: " ++ JSON_to_string (snd p2)) :: map (fun p => """" ++ json_escape (fst p) ++ """: " ++ JSON_to_string (snd p)) ms') ++ " }" ++ rest))
        by (first [ reflexivity | (clear Hpv IHms; len_lia) ]).
      assert (Helen : String.length (String.concat ", " (map (fun p => """" ++ json_escape (fst p) ++ """: " ++ JSON_to_string (snd p)) (p2 :: ms')) ++ " }") < f)
        by (clear Hpv IHms; cbn [map]; len_lia).
      pose proof (IHms f rest (fun w Hw => Hpv w (or_intror Hw)) Helen) as HIH.
      cbn [map] in HIH. simpl in HIH |- *. rewrite HIH. reflexivity.
Qed.

(* ===================== parse_value dispatch reductions ===================== *)
Lemma parse_value_array : forall f X, parse_value (S f) ("[" ++ X) = parse_elems f X.
Proof. reflexivity. Qed.

Lemma parse_value_object : forall f X, parse_value (S f) ("{ " ++ X) = parse_entries f X.
Proof. reflexivity. Qed.

Lemma parse_value_string : forall f s rest,
  parse_value (S f) (JSON_to_string (JSON_String s) ++ rest) = Some (JSON_String s, rest).
Proof.
  intros f s rest. rewrite JSON_to_string_String.
  change (String json_quote (json_escape s ++ String json_quote "") ++ rest)
    with (String json_quote ((json_escape s ++ String json_quote "") ++ rest)).
  cbn [parse_value].
  replace (isc json_quote 91) with false by reflexivity.
  replace (isc json_quote 123) with false by reflexivity.
  rewrite eqb_q_q. rewrite str_app_assoc.
  change (String json_quote "" ++ rest) with (String json_quote rest).
  rewrite read_str_body_escape. reflexivity.
Qed.

Lemma digit_isc91  : forall c, is_digit c = true -> isc c 91 = false.
Proof. intros c H. apply is_digit_bounds in H. apply isc_false_of_neq; lia. Qed.
Lemma digit_isc123 : forall c, is_digit c = true -> isc c 123 = false.
Proof. intros c H. apply is_digit_bounds in H. apply isc_false_of_neq; lia. Qed.
Lemma digit_neq_quote : forall c, is_digit c = true -> Ascii.eqb c json_quote = false.
Proof. intros c H. apply Ascii.eqb_neq. intro Heq. subst c. apply is_digit_bounds in H.
  assert (nat_of_ascii json_quote = 34) by reflexivity. lia. Qed.
Lemma digit_neq_t : forall c, is_digit c = true -> Ascii.eqb "t"%char c = false.
Proof. intros c H. apply Ascii.eqb_neq. intro Heq. subst c. apply is_digit_bounds in H.
  assert (nat_of_ascii "t"%char = 116) by reflexivity. lia. Qed.
Lemma digit_neq_f : forall c, is_digit c = true -> Ascii.eqb "f"%char c = false.
Proof. intros c H. apply Ascii.eqb_neq. intro Heq. subst c. apply is_digit_bounds in H.
  assert (nat_of_ascii "f"%char = 102) by reflexivity. lia. Qed.

Lemma parse_bool_lit_digit : forall c X, is_digit c = true -> parse_bool_lit (String c X) = None.
Proof.
  intros c X H. unfold parse_bool_lit. cbn [strip_prefix].
  rewrite (digit_neq_t c H), (digit_neq_f c H). reflexivity.
Qed.

Lemma parse_value_nat : forall f n rest, stops rest = true ->
  parse_value (S f) (JSON_to_string (JSON_Nat n) ++ rest) = Some (JSON_Nat n, rest).
Proof.
  intros f n rest Hstops.
  replace (JSON_to_string (JSON_Nat n)) with (nat_to_string n) by reflexivity.
  destruct (nat_to_string_first_digit n) as (c0 & r0 & Hr & Hc).
  assert (Hpn : parse_nat_lit (nat_to_string n ++ rest) = Some (n, rest))
    by (apply parse_nat_lit_correct; exact Hstops).
  rewrite Hr in *.
  change ((String c0 r0) ++ rest) with (String c0 (r0 ++ rest)) in *.
  cbn [parse_value].
  rewrite (digit_isc91 c0 Hc), (digit_isc123 c0 Hc), (digit_neq_quote c0 Hc).
  rewrite (parse_bool_lit_digit c0 (r0 ++ rest) Hc).
  rewrite Hpn. reflexivity.
Qed.

Lemma parse_value_bool : forall f b rest,
  parse_value (S f) (JSON_to_string (JSON_Boolean b) ++ rest) = Some (JSON_Boolean b, rest).
Proof.
  intros f b rest. destruct b.
  - replace (JSON_to_string (JSON_Boolean true)) with "true" by reflexivity.
    change ("true" ++ rest) with (String "t"%char ("rue" ++ rest)).
    cbn [parse_value].
    replace (isc "t"%char 91) with false by reflexivity.
    replace (isc "t"%char 123) with false by reflexivity.
    replace (Ascii.eqb "t"%char json_quote) with false by reflexivity.
    change (String "t"%char ("rue" ++ rest)) with (JSON_to_string (JSON_Boolean true) ++ rest).
    rewrite (parse_bool_lit_correct true rest). reflexivity.
  - replace (JSON_to_string (JSON_Boolean false)) with "false" by reflexivity.
    change ("false" ++ rest) with (String "f"%char ("alse" ++ rest)).
    cbn [parse_value].
    replace (isc "f"%char 91) with false by reflexivity.
    replace (isc "f"%char 123) with false by reflexivity.
    replace (Ascii.eqb "f"%char json_quote) with false by reflexivity.
    change (String "f"%char ("alse" ++ rest)) with (JSON_to_string (JSON_Boolean false) ++ rest).
    rewrite (parse_bool_lit_correct false rest). reflexivity.
Qed.

(* ===================== main round-trip theorem ===================== *)
Lemma pv_correct : forall j fuel rest,
  String.length (JSON_to_string j) < fuel -> stops rest = true ->
  parse_value fuel (JSON_to_string j ++ rest) = Some (j, rest).
Proof.
  apply (JSON_ind_better (fun j => forall fuel rest,
    String.length (JSON_to_string j) < fuel -> stops rest = true ->
    parse_value fuel (JSON_to_string j ++ rest) = Some (j, rest))).
  - (* JSON_Object m *) intros m IHm fuel rest Hlen Hstops.
    destruct fuel as [| f]; [ exfalso; cbn [JSON_to_string] in Hlen; clear IHm Hstops; len_lia | ].
    cbn [JSON_to_string]. repeat rewrite str_app_assoc.
    rewrite parse_value_object.
    apply (pen_correct m f rest IHm).
    cbn [JSON_to_string] in Hlen. clear IHm Hstops. len_lia.
  - (* JSON_Array l *) intros l IHl fuel rest Hlen Hstops.
    destruct fuel as [| f]; [ exfalso; cbn [JSON_to_string] in Hlen; clear IHl Hstops; len_lia | ].
    cbn [JSON_to_string]. repeat rewrite str_app_assoc.
    rewrite parse_value_array.
    apply (pe_correct l f rest IHl).
    cbn [JSON_to_string] in Hlen. clear IHl Hstops. len_lia.
  - (* JSON_String s *) intros s fuel rest Hlen Hstops.
    destruct fuel as [| f]; [ exfalso; cbn [JSON_to_string] in Hlen; clear Hstops; len_lia | ].
    apply parse_value_string.
  - (* JSON_Nat n *) intros n fuel rest Hlen Hstops.
    destruct fuel as [| f]; [ exfalso; replace (JSON_to_string (JSON_Nat n)) with (nat_to_string n) in Hlen by reflexivity;
                              destruct (nat_to_string_first_digit n) as (c0 & r0 & Hr & _); rewrite Hr in Hlen; clear Hstops; len_lia | ].
    apply parse_value_nat; exact Hstops.
  - (* JSON_Boolean b *) intros b fuel rest Hlen Hstops.
    destruct fuel as [| f]; [ exfalso; destruct b; cbn [JSON_to_string] in Hlen; clear Hstops; len_lia | ].
    apply parse_value_bool.
Qed.

(* json_from_string is already defined above in the driver section. *)
Lemma str_app_nil_r : forall s, s ++ "" = s.
Proof. induction s as [| c s IH]; simpl; [reflexivity | now rewrite IH]. Qed.

Theorem json_canonical : forall j, json_from_string (JSON_to_string j) = res j.
Proof.
  intro j. unfold json_from_string.
  pose proof (pv_correct j (S (String.length (JSON_to_string j))) "") as H.
  rewrite str_app_nil_r in H.
  rewrite H; [ reflexivity | apply Nat.lt_succ_diag_r | reflexivity ].
Qed.

