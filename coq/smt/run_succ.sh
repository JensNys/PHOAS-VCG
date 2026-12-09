#!/bin/sh
# Generate the verification condition of the succ contract, export it to
# succ_vc.smt2 and check it with z3. The verification condition is closed, so
# "sat" means it holds (and so does the contract), "unsat" means it does not.
set -eu
cd "$(dirname "$0")/.."

# 1. build the Rocq development
rocq makefile -f _CoqProject -o Makefile.coq
make -f Makefile.coq

# 2. extract the pipeline to OCaml and run it: this writes succ_vc.smt2
cd smt
rocq compile -R ../theories Phoas succ_smt.v
ocaml succ_smt.ml

echo "--- succ_vc.smt2 ---"
cat succ_vc.smt2

# 3. call the SMT solver
echo "--- z3 ---"
z3 succ_vc.smt2
