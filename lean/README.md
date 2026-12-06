# f(4, 2) = 18615 in Lean 4

A Lean 4 formalization of the exact value of the Zimin-avoidance function for the pattern `Z₄` over the binary
alphabet. It proves that:

* there is a binary word of length 18614 avoiding `Z₄`;
* every binary word of length 18615 contains `Z₄`;
* hence `f(4, 2) = 18615`.

The proof uses Lean 4 (`leanprover/lean4:v4.19.0`) with Mathlib. All its computations are done by the Lean kernel: the
sources contain no `native_decide` and no `sorry`. The two final theorems depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## What to read

The statement needs only two short files:

* [`Zimin/Words.lean`](Zimin/Words.lean), the definitions `Word`, `Factor`, `zimin`, `MorphicInstance` and
  `MorphicFree`: binary words, factors, the Zimin patterns, non-erasing morphic instances, avoidance;
* [`Zimin/Main.lean`](Zimin/Main.lean): the two final theorems, with their statements written out in these terms.

Everything else is proof.

## How to check

```
lake exe cache get        # Mathlib, at the pinned commit
lake build                # the whole proof, from source
lake env lean AxiomsCheck.lean
```

The last command prints the axioms of both final theorems.

A clean build of exactly these sources was verified on x86-64 Linux with Lean 4.19.0 and the pinned Mathlib revision. With one Lean compiler at a time, `lake build` took 27 h 39 min. Fetching the dependency cache took 1 min 50 s, and checking the axioms of both final theorems took 23 s. The entire workload peaked at 10.64 GiB of memory. The installed dependencies occupied 5.58 GiB and the project build directory occupied 7.09 GiB. All 4 597 project modules compiled without errors. The build log has 8 warnings: 3 unused variables, 4 tactic calls that a simpler form would replace, and 1 deprecated lemma name. Both public theorems depend exactly on `propext`, `Classical.choice` and `Quot.sound`.

## Independent check

The proof was also checked by a second kernel, written independently of Lean: nanoda, in Rust. From an export of this project it checked again every declaration that the two final theorems depend on. [`INDEPENDENT_CHECK.md`](INDEPENDENT_CHECK.md) gives the result and the commands to repeat it.

## Structure

| Directory | Content |
|---|---|
| `Zimin/Words.lean` | definitions |
| `Zimin/F42/Z3Table` | the stored table of the 77 381 binary words avoiding `Z₃`, in 303 pages |
| `Zimin/F42/Z3Core`, `Z3Prefix`, `Z3Upto11`, `Z3Upto12` | the first 3 584 words of the table; completeness for lengths up to 11 and 12 |
| `Zimin/F42/Z3Full`, `Z3FullCover` | the table over all 303 pages with its first checks of nodes, order and branches; both extensions of the 48 words of length 28 contain `Z₃` |
| `Zimin/F42/Z3Tree` | completeness for lengths 13 … 28 and for all lengths: the table is the complete list (`FullTree`, `CountFull`) |
| `Zimin/F42/LabelDictionary` | the 3 502 labels: the binary minimal instances of `Z₃` |
| `Zimin/F42/LabelTables` | advances, tails and the 77 016 transition triples of the labels |
| `Zimin/F42/BlockWalks` | scan of a word, loops, blocks, the automaton of block walks, word → path in the block graph |
| `Zimin/F42/LabelGraph` | the arcs of the weighted graph against the label tables |
| `Zimin/F42/BlockCatalogue` | the catalogue of block walks, its cover by the graph rows, and the final bounds |
| `Zimin/F42/Lower` | the word of length 18614 avoiding `Z₄` |
| `Zimin/GraphCheck`, `Zimin/Data`, `Zimin/Checker`, `Zimin/Certificates`, … | the weighted graph and the bound 18614 on its paths |

Many modules are generated data with kernel checks. The 4 597 project modules comprise 4 595 proof modules,
[`Zimin/Main.lean`](Zimin/Main.lean) with the two public theorems, and the library root [`Zimin.lean`](Zimin.lean),
which imports `Zimin.Main`.

## Provenance

These sources are the import closure of the two final theorems in the development of the proof, taken at one fixed
snapshot and prepared for reading by a script. The script replaced the working names of the development by the names
used here, rewrote the comments for a reader who has only this directory and the paper, and removed the `#print axioms`
lines of the library modules ([`AxiomsCheck.lean`](AxiomsCheck.lean) prints the axioms of the final theorems instead).
It did not change the proofs: after the inverse renaming every module has exactly the lines of code of its source,
comments aside, and the script checks this for every module.

[`MAPPING.json`](MAPPING.json) records the snapshot, the revision of the script (commit `a12ed0ff8990442f5c41910e69f343098bbad07a`), the table of names
and the SHA-256 of every proof module before and after. The documentation generator for this edition is commit `4262ae59fdc8647c2b01c0d324156907e4925c58`.
