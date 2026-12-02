{ lib
, mkCoqDerivation
, stdlib
, stdpp
, ...
}:

mkCoqDerivation {
  pname = "phoas-vcg";
  version = "0.1.0";
  src = lib.fileset.toSource {
    root = ./coq;
    fileset = lib.fileset.unions [
      ./coq/_CoqProject
      ./coq/Makefile
      ./coq/theories
    ];
  };
  propagatedBuildInputs = [ stdlib stdpp ];
  meta = {
    description = "Constraint generation with parametric higher-order abstract syntax";
    license = lib.licenses.bsd2;
  };
}
