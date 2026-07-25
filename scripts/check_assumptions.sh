#!/bin/sh
# Regression guard: the development must stay axiom-free.
#
#   1. source-level: no `Axiom`/`Admitted` declarations in theories/
#   2. transitive:   representative results (the JSON text boundary + a derived
#      instance's AST and text round trips) must report
#      "Closed under the global context" -- catches axioms leaking through
#      dependencies, which a source grep cannot see.
#
# Exits non-zero on any axiom. Run from the repository root.

set -eu

if command -v opam >/dev/null 2>&1; then
  eval "$(opam env)"
fi

echo "== building =="
dune build

echo "== source-level axiom check (theories/) =="
if grep -rEn '^[[:space:]]*(Axiom|Admitted)[[:space:]]' theories/; then
  echo "FAIL: Axiom/Admitted declaration found in theories/."
  exit 1
fi
echo "  ok: no Axiom/Admitted in theories/"

echo "== transitive axiom check (Print Assumptions) =="
out=$(rocq c \
  -Q _build/default/theories RocqJSON \
  -Q _build/default/derivers rocq_json_derivers \
  scripts/check_assumptions.v 2>&1)
rm -f scripts/check_assumptions.vo scripts/check_assumptions.vos \
      scripts/check_assumptions.vok scripts/check_assumptions.glob \
      scripts/.check_assumptions.aux 2>/dev/null || true
printf '%s\n' "$out"
if printf '%s\n' "$out" | grep -q 'Axioms:'; then
  echo "FAIL: a checked result depends on axioms (see 'Axioms:' above)."
  exit 1
fi
if ! printf '%s\n' "$out" | grep -q 'Closed under the global context'; then
  echo "FAIL: expected 'Closed under the global context' output not found."
  exit 1
fi

echo "OK: development is axiom-free on all checked results."
