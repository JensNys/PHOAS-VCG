#!/bin/sh
# Generate the verification conditions of all example contracts, export them
# to vc_<name>.smt2 and check each with z3. A verification condition is
# closed, so "sat" means it holds (and so does the contract), "unsat" means
# it does not. mySum2 has a verification condition that does not hold.
set -eu
cd "$(dirname "$0")/.."

# 1. build the Rocq development
rocq makefile -f _CoqProject -o Makefile.coq
make -f Makefile.coq

# 2. extract the pipeline to OCaml and run it: this writes vc_<name>.smt2
cd smt
rocq compile -R ../theories Phoas examples_smt.v
ocaml examples_smt.ml

# 3. call the SMT solver on every verification condition
for f in vc_*.smt2; do
  printf '%-22s %s\n' "$f" "$(z3 "$f")"
done
