From RocqJSON Require Import JSON_Type.
From RocqCandy Require Export All.
From Stdlib Require Import Ascii String.

Open Scope string_scope.

(* JSON string escaping. This is required for JSON_to_string to be injective:
   without it, a string or object key containing a double-quote character could
   make two distinct JSON values render to the same text (e.g. a two-entry
   object and a one-entry object whose key embeds the quote and comma bytes).
   We escape the backslash (ascii 92) and double-quote (ascii 34) characters,
   which is enough to recover injectivity and matches standard JSON escaping. *)
Definition json_quote  : ascii := ascii_of_nat 34.   (* double-quote character *)
Definition json_bslash : ascii := ascii_of_nat 92.   (* backslash character *)

Definition json_escape_char (c : ascii) : string :=
  if Ascii.eqb c json_quote then String json_bslash (String c EmptyString)
  else if Ascii.eqb c json_bslash then String json_bslash (String c EmptyString)
  else String c EmptyString.

Fixpoint json_escape (s : string) : string :=
  match s with
  | EmptyString => EmptyString
  | String c rest => json_escape_char c ++ json_escape rest
  end.

Fixpoint JSON_to_string
    `{Stringifiable bool, Stringifiable nat, Stringifiable string} 
    (j : JSON) : string :=
  match j with
  | JSON_Boolean b => to_string b
  | JSON_String s => """" ++ json_escape (to_string s) ++ """"
  | JSON_Nat n => to_string n
  | JSON_Array ls => "[" ++ String.concat ", " (map JSON_to_string ls) ++ "]"
  | JSON_Object m => 
      "{ " ++ String.concat ", " 
      (map (fun p => """" ++ json_escape (fst p) ++ """: " ++ JSON_to_string (snd p)) m) ++ " }"
  end.

Close Scope string_scope.
