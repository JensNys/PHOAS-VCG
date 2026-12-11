(* Export the verification conditions of all example program contracts to
   SMT-LIB files, one file per program contract. Run it with
   ./run_examples.sh, which then calls z3 on every file. See succ_smt.v for how the extraction works. *)

From Stdlib Require Import Strings.String Lists.List Extraction ExtrOcamlBasic ExtrOcamlNativeString.
From Phoas Require Import foas vcGen smtlib examples.
Import ListNotations.
Local Open Scope string_scope.

Parameter write_file : string -> string -> unit.
Extract Constant write_file =>
  "(fun file contents ->
     let oc = open_out file in
     output_string oc contents;
     close_out oc)".

(* the example program contracts, with the name of their SMT-LIB file *)
Definition contracts : list (string * Foas.ProgContract) :=
  [ ("succ", [Examples.succ_contract]);
    ("succ_shifted", [Examples.succ_shifted_contract]);
    ("positive", [Examples.positive_contract]);
    ("add5to1", [Examples.add5to1_contract]);
    ("absoluteValue", [Examples.absoluteValue_contract]);
    ("square", [Examples.square_contract]);
    ("mySum", [Examples.mySum_contract]);
    ("mySum_wrong", [Examples.mySum_wrong_contract]);
    ("infinite1", [Examples.infinite_contract1]);
    ("infinite2", [Examples.infinite_contract2]);
    ("quadruple", Examples.quadruple_program_contract);
    ("even_odd", Examples.even_odd_contract);
    ("main", Examples.main_program_contract) ].

Definition export (c : string * Foas.ProgContract) : unit :=
  write_file ("vc_" ++ fst c ++ ".smt2") (Smtlib.validity_script (vcg.vc_foas (snd c))).

(* the units are forced one after another by the extracted OCaml code *)
Definition main : list unit := map export contracts.

(* see succ_smt.v: refer to OCaml's String module as Stdlib.String *)
Extract Inductive string => "string"
  [ """"""
    "(fun (c, s) -> Stdlib.String.make 1 c ^ s)" ]
  "(fun f0 f1 s ->
      let l = Stdlib.String.length s in
      if l = 0 then f0 () else f1 (Stdlib.String.get s 0) (Stdlib.String.sub s 1 (l-1)))".

Set Extraction Output Directory ".".
Extraction "examples_smt.ml" main.
