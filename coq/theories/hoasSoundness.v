From Stdlib Require Import
  Classes.Morphisms
  NArith.BinNat
  Relations.Relation_Definitions
  ZArith.BinInt.

From Stdlib Require Import ZArith.ZArith Strings.String.
Require Import stdpp.gmap.
From Stdlib Require Import Program.Equality.

From stdpp Require Import options.
From Stdlib Require Import Program.Basics.
Local Open Scope program_scope.
From stdpp Require Import
  gmap mapset option stringmap.

Import EqNotations.
Set Implicit Arguments.
From Stdlib Require Import Logic.FunctionalExtensionality.

From Phoas Require Import programmingLanguage foas phoas hoas vcGen.

(* The HOAS verification condition is sound w.r.t. the operational semantics *)

  Section Hoas_Sound.


  




  (* When the verification condition of a program contract holds, every
     function contract holds for the program.

     Still to be proven. The proof is an induction on the evaluation
     (PL.evalStm) of a function body, for all function contracts at once: the
     VCG assumes the postcondition of a contract at every call, and the
     induction hypothesis says that the contract holds for that call, whose
     evaluation is a sub-derivation. *)
  Lemma adequate (cs : Hoas.ProgContract) :
    Hoas.semant (vcg.vc_just_hoas cs) -> Hoas.prog_contract_semant cs.
  Proof.
  Admitted.

  End Hoas_Sound.
