(* End-to-end example: generate the verification condition of the succ
   contract, export it to an SMT-LIB file and check it with an SMT solver.

   Rocq cannot write files itself, so the pipeline is extracted to OCaml.
   Writing a file is the only primitive that is given directly in OCaml
   (write_file below); everything else (the verification condition generator
   and the SMT-LIB export) is the extracted Rocq code.

   Run it with ./run_succ.sh, which compiles this file, runs the extracted
   program (producing succ_vc.smt2) and calls z3 on the result. *)

From Stdlib Require Import Strings.String Lists.List Extraction ExtrOcamlBasic ExtrOcamlNativeString.
From Phoas Require Import foas vcGen smtlib examples.
Import ListNotations.

(* writing a file, realised in OCaml *)
Parameter write_file : string -> string -> unit.
Extract Constant write_file =>
  "(fun file contents ->
     let oc = open_out file in
     output_string oc contents;
     close_out oc)".

(* write the SMT-LIB validity check of a FOAS proposition to a file *)
Definition export_to_file (file : string) (p : Foas.prop) : unit :=
  write_file file (Smtlib.validity_script p).

(* the verification condition of the succ contract:
   forall x, x >= 0 -> succ(x) = result -> result > 0 /\ result > x *)
Definition main : unit :=
  export_to_file "succ_vc.smt2" (vcg.vc_foas [Examples.succ_contract]).

(* Rocq strings become OCaml strings (ExtrOcamlNativeString). That library
   refers to OCaml's String module, but stdpp also has a module String that
   is extracted as well and shadows it, so we refer to OCaml's module as
   Stdlib.String instead. *)
Extract Inductive string => "string"
  [ """"""
    "(fun (c, s) -> Stdlib.String.make 1 c ^ s)" ]
  "(fun f0 f1 s ->
      let l = Stdlib.String.length s in
      if l = 0 then f0 () else f1 (Stdlib.String.get s 0) (Stdlib.String.sub s 1 (l-1)))".

Set Extraction Output Directory ".".
Extraction "succ_smt.ml" main.
