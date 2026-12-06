# Verification kit for f(4,2) = 18615

The longest binary words avoiding the fourth Zimin pattern have length 18614; f(4,2) = 18615.
This directory reproduces the finite computations of the paper (`../paper/main.pdf`) with
ordinary programs, in about a minute:

    python3 -O verify.py --output verification-run

Requirements: Python 3.10 or later (standard library only) and a C++17 compiler (`g++`, or
`--cxx`).  No optimizer, SAT solver, network or version-control checkout is used at run time.
The last lines of a successful run are

    VERIFIED: f(4,2)=18615; maximum Z4-avoiding binary length=18614
    Two computational routes for the upper bound agree; the witness was checked factor by factor.
    Third enumeration: the whole block catalogue (55814 keys) was re-enumerated and compared; ...
    Data of the Lean sources: all 139834 arcs, both tables, the set U and the witness ...

Any missing file, failed stage, time-out or deviating number gives `FAIL OR INCOMPLETE` on
stderr and exit status 1; there is then no positive result.  `python3 -O` disables no check.
Every stage is mandatory and is limited to 900 seconds.

## Stages (Appendix C of the paper)

1. The first implementation (`first/`): finite base, full block enumeration compared with the
   catalogue, both potential tables, the cut, eight mathematical negative controls.
2. `paper_check.py`, a second implementation written from the definitions of the paper:
   recomputes the finite structures and checks both tables; compares the catalogue with the
   supplied file, and all arcs, the reduced costs under D0 and the set U with stage 1; seven
   negative controls; the witness by the distance criterion.
3. `witness/independent_zimin.cpp`: the witness factor by factor (all 173249805 factors).
4. `example_check.py`: exact scans and queues of the two small examples of the paper.
5. `fable_check.py`, a third implementation, separately written but not blind (its author had
   read the first two): enumerates the block walks from all 3502 entry labels and compares the
   whole map key -> maximal internal advance with the supplied catalogue; applies four
   corruptions to the catalogue and requires the comparison itself to reject each; checks every
   loop word, the examples, the witness, both tables and the cut; compares the blocks of all
   Z4-free words of length 20 and of random longer ones with the catalogue; and recomputes the
   numbers printed in the paper.
6. `lean_data_check.py`: reads the finite data stored in the Lean sources (`../lean`, or
   `--lean DIR`) as text and compares them with the arcs computed in stage 1, with both tables,
   with the set U and with the witness.  `--without-lean` omits this stage for a copy of the kit
   without the Lean sources; the verdict then says so.

## Files

`NUMBERS_MAP.md` maps every number of the paper that is established by computation to the stage
and output field that reproduces it.  `SOURCE_MAP.md` gives the role and the hash of every
input.  `MANIFEST.json` lists the SHA-256 hash of every file; the driver checks it first.
`MAPPING.json` records how the files were prepared from the development of the proof.

The programs of the first implementation were written at earlier stages of the work.  They
also perform some checks that the present proof does not use (on an earlier, shorter word, on
zero-loss points and on stored paths); the files they read for this are marked as diagnostic
fixtures in `SOURCE_MAP.md`.  Their documentation, and that of `paper_check.py`, refers to
statements by their numbers in earlier editions of the paper; Table 4 of the paper relates the
numbering of Version 2.3 to the present one.

This kit replays finite computations.  The proof of the theorem, including the general
arguments, is checked formally in the Lean development (`../lean`).

Programs: Apache License 2.0.  Data: Creative Commons Attribution 4.0.  See `../LICENSES.md`.
