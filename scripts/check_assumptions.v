(* Regression guard: every representative result must be axiom-free.

   This is the check whose absence let an inconsistent axiom + admitted parser
   silently underpin the "certified" guarantee.  scripts/check_assumptions.sh
   compiles this file and fails if any "Axioms:" appears in the output.

   It covers the JSON text boundary (parser + its round-trip theorem and the
   Stringifiable instances) and a freshly derived instance's AST and text
   round-trips. *)
From RocqJSON Require Import JSON JSON_Derive JSON_Axioms JSON_Stringifiable.
Local Open Scope string_scope.
Set Warnings "-notation-overridden,-require-in-module".

Elpi derive.jsonifiable list.
Print list_to_json.
Check list_Jsonifiable.

Inductive Message (A : Type) :=
| Ping
| Data : nat -> A -> Message A
| Tagged (label : string) (payload : A).
Elpi derive.jsonifiable Message.
Print Message_Jsonifiable.
Compute (to_JSON (Ping nat)).

Inductive CheckRole : Type :=
| CAdmin
| CMod (level : nat)
| CUser (id : nat) (name : string).
Elpi derive.jsonifiable CheckRole.

(* AST round trip for a derived instance *)
Example check_ast : from_JSON (to_JSON (CMod 2)) = res (CMod 2)
  := canonical_jsonification (CMod 2).

(* full text boundary: Rocq value -> JSON text -> Rocq value, via the parser *)
Example check_text : forall r : CheckRole, from_string (to_string r) = res r.
Proof. intro r. erewrite canonical_stringification. reflexivity. Qed.

Print Assumptions JSON_canonical_stringification.
Print Assumptions Stringifiable_JSON.
Print Assumptions Stringifiable_Jsonifiable_A.
Print Assumptions check_ast.
Print Assumptions check_text.
