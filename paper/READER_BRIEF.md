# Reader brief — Binary words avoiding the fourth Zimin pattern: f(4,2) = 18615

[Preprint on arXiv](https://arxiv.org/abs/2612.15624) · [PDF of arXiv:2612.15624v1](https://arxiv.org/pdf/2612.15624v1) · [Verification kit and Lean proof (v2.5)](https://github.com/Gruznov/zimin-f42/releases/tag/v2.5)

**Version 2.5, 2026-12-04.** Main result: f(4,2)=18615, or equivalently the longest binary words avoiding Z4 have length 18614. Substitutions are non-erasing and distinct variables need not have distinct images. The theorem is proved in the paper and, formally, in Lean 4; statement numbers below are those of the paper, and the comments of the Lean sources cite the same numbers.

## Reading route

Start with Section 1.3 and Figure 1 (the three steps and what each uses), Example 3.9 (the scan of 0^14: advances are not instance lengths), Example 4.9 with the table of queues in Section 4.3 (interlocking recurrences in (01)^7) and Example 4.14 (two block walks).

The general arguments, in the order of the proof: the scan records every occurrence of a minimal Z3-instance (Lemmas 3.6–3.8); a recurrence of a label forces the stretch of the scan between its two occurrences (Lemmas 4.2, 4.3; Lemma 4.2(a) shows that every loop word is Z4-free, so no loop has to be filtered out); blocks have pairwise disjoint label sets (Lemma 4.8); **Theorem 4.16** — every block of a real avoiding word is a walk of the pending-loop automaton, with all queue flags, rules (R1)–(R4) and conditions (W1)–(W5) justified; Proposition 5.2 maps a word to a valid path of value at least its length. Only this direction is used; no path is converted back into a word.

Lemma 6.2 writes the value of a path as a constant minus non-negative losses. Lemma 6.3 is the two-table cut. At threshold 18615 the table D0 has budget 1 and makes the arc of the key (0^7,0^7,{0^7}) compulsory (omission price 25). The table D* has budget 100000083 at scale 10^8. Among all arcs entering the supplied set U that are within the first budget, the least excess under D* is 100126431. So no path within both budgets reaches the compulsory arc (Finite fact 6.4, Theorem 6.5). The budgets are not added.

The lower bound is the supplied word, checked over all 173249805 factors by the type recurrence of Rytter–Shur (Lemma 7.2), and independently by the criterion of spaced occurrences (Lemma 2.5). Corollary 7.5 and Remark 7.6 show that the upper-bound argument is tight on this word.

## Two ways to check

**The kit** (directory `kit`, about one minute). It recomputes the finite facts with ordinary programs:

```sh
python3 -O verify.py --output verification-run
```

Only the Python 3 standard library and a C++17 compiler are required. No network, version-control checkout or optimiser is used. Six mandatory stages run, each limited to 900 seconds:

1. the first implementation: finite base, full block enumeration compared with the catalogue, both tables, the cut, eight negative controls;
2. `paper_check.py`, a second implementation: the same objects; all arcs, the D0 reduced costs and U compared with stage 1; seven negative controls;
3. the all-factor C++ check of the witness;
4. the two small examples by direct border tests;
5. `fable_check.py`, a third implementation, separately written but not blind: all block walks from all 3502 entry labels, the whole map key → maximal internal advance compared with the supplied catalogue, four corruptions of the catalogue rejected by that comparison, every loop word, the witness, both tables, the cut, tests on real words, and every number that the paper quotes;
6. `lean_data_check.py`: the finite data stored in the Lean sources (139834 arcs, both tables, the set U, the word) compared with the data of the kit.

`NUMBERS_MAP.md` maps each computed number of the paper to the stage and output field that reproduces it.

**The formal proof** (directory `lean`, about 28 hours of one processor core). Theorem 1.1 is proved in Lean 4 with Mathlib from the definitions; the statement is in `Zimin/Words.lean` (definitions) and `Zimin/Main.lean` (two theorems), and Section 8.2 of the paper explains how to read it. All computations are done by the kernel of Lean (no `native_decide`, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`). A second kernel written independently in Rust (nanoda) checked the same proof again (Section 8.3). Tables 2 and 3 of the paper relate the lemmas, the theorem on blocks and the finite facts to the Lean theorems.

What the formal proof covers: the general arguments of Sections 2–6 (Lemma 2.5 for n = 3, the case that is used) and the finite facts in the form in which the proof uses them; the lower bound is checked by the distance criterion of Lemma 2.5. What it does not contain: the exact numbers of block walks and keys and the attainment of the catalogue values (Finite fact 4.19 is used, and formally proved, only as an upper bound for the blocks), the counts stated in Finite fact 6.4 (only its conclusion, that no affordable arc enters U, is proved), Lemmas 7.1 and 7.2 on Zimin types, Corollaries 1.2 and 7.5, and the descriptive figures of Remarks 6.6 and 7.6. The lemmas and corollaries in this list are proved in the paper; the numbers are computed by the kit.

## Questions for a mathematical reader

1. Do Lemmas 3.6–3.8 really make the scan record every label occurrence needed later, including the first piece, the tail and touching occurrences?
2. Does Theorem 4.16 justify every queue flag, role and counter condition for arbitrary avoiding words, not only for the examples? Is the flag update at an open role (the case k = next(m)) complete?
3. Does keeping only the maximal internal advance of each key (Definition 4.17, Corollary 4.18) preserve the one-way reduction of Proposition 5.2, with disjoint label sets as the only side condition?
4. Are non-negativity, single use of arcs and both end terms accounted for in the loss identity (Lemma 6.2) and in its use in Lemma 6.3?
5. Is Appendix A sufficient to reimplement the finite computations without consulting the programs?

## What this edition is

Version 2.5 adds to Version 2.4 the account of the formal proof (the end of Section 1.4, Sections 8.2, 8.3 and 8.6, Appendix D, Tables 2 and 3), the comparison of the Lean data with the kit (stage 6), the name of the author and the description of the repository. Displayed formulas are now numbered by section, as the Lean sources cite them: (1.1), (3.1), (4.1). The statements, the proofs and their numbers in Sections 2–7 are unchanged, and so are the data, the witness and the certificates.

Section 8.5 discloses the use of AI systems in the research, the programs, the formal proof and the text. The work has not been externally refereed.
