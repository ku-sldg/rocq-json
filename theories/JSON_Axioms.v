(* JSON string <-> value conversion is now fully verified.

   JSON_from_string is the real parser from JSON_Parser, and
   JSON_canonical_stringification is a kernel-checked theorem.  This file
   formerly declared an `Admitted` parser and an `Axiom` for the round trip;
   both are now discharged.  The names are kept so downstream code
   (JSON_Stringifiable's Stringifiable JSON instance) is unaffected. *)
From RocqJSON Require Import JSON_Type JSON_Stringification JSON_Parser.
From RocqCandy Require Export All.

Definition JSON_from_string : string -> Result JSON string :=
  JSON_Parser.json_from_string.

Theorem JSON_canonical_stringification :
  forall j : JSON,
  JSON_from_string (JSON_to_string j) = res j.
Proof. exact JSON_Parser.json_canonical. Qed.
