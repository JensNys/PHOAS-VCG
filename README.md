# PHOAS-VCG
A development for generating verification conditions using PHOAS as intermediate language during the generation. These can be outputted to the SMT-LIB format and solved by an external SMT solver. Additionally includes development of mechanized well-formedness and soundness proofs. 

You can build the project by running 
```
rocq makefile -f _CoqProject -o Makefile.coq && make -f Makefile.coq -j8
```
You can run the verification condition generator on some examples and solving them with Z3 by running 
```
./coq/smt/run_examples.sh
```


# Conferences
Below is a table of conferences and their deadlines. When the next deadline is not yet known I included the deadline of the previous year

| Conference | Year | Deadline | Status |
|---|---|---|---|
| ICFP | 2027 | Thu 25 Feb 2027 | |
| ITP | 2026 | 19 Feb 2026 | Passed |
| ITP | 2027 | | 15 Feb 2026 |
| CPP | 2027 | 3 Sep 2026 | Passed |
| CPP | 2028 | | Not known yet |
| ESOP | 2027 | 28 May 2026 | Passed |
| ESOP | 2027 | 15 Oct 2026 | Too soon |
| ESOP | 2028 | | Not known yet |
| ECOOP | 2027 | 19 Nov 2026 and 11 Feb 2027 | |

The ITP deadline is on February 15 but the abstract deadline is on February 8 2027.
