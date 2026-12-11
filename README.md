# f(4, 2) = 18615: binary words avoiding the fourth Zimin pattern

**Preprint** · [arXiv:2612.15624](https://arxiv.org/abs/2612.15624) [math.CO] · [PDF](https://arxiv.org/pdf/2612.15624) · [DOI](https://doi.org/10.48550/arXiv.2612.15624)

Mikhail Gruznov (2026). *Binary words avoiding the fourth Zimin pattern: the exact threshold $f(4,2)=18615$.*

[Version 1 of the preprint](https://arxiv.org/abs/2612.15624v1) links to [release v2.5](https://github.com/Gruznov/zimin-f42/releases/tag/v2.5) for the [manuscript](paper/main.pdf), verification kit and Lean 4 proof.

The Zimin patterns are `Z₁ = x₁`, `Zₙ₊₁ = Zₙ xₙ₊₁ Zₙ`. A word *contains* `Zₙ` if one of its factors is the image of
`Zₙ` under a substitution of non-empty words for the variables (different variables may have the same image), and
`f(n, q)` is the least length from which every word over `q` letters contains `Zₙ`.

**Theorem.** The longest binary words avoiding `Z₄` have length 18614. Equivalently, `f(4, 2) = 18615`.

The previously published bounds were `10483 ≤ f(4, 2) ≤ 236489`.

**Related work.** [Zimin words](https://github.com/Gruznov/zimin-words) brings together further results on Zimin patterns, including Lean 4 proofs of $f(3,3)=151$, $f(3,4)=1099$ and $f(3,5)=10631$.

## What is here

| Directory | Content | How to check it |
|---|---|---|
| [`paper/`](paper) | the paper (PDF and LaTeX source) and a short reader brief | read it |
| [`kit/`](kit) | the verification kit: programs and data that recompute the finite facts of the paper | `python3 -O verify.py --output verification-run`, about one minute |
| [`lean/`](lean) | a formal proof of the theorem in Lean 4 with Mathlib | `lake exe cache get && lake build`, about 28 hours on one core |

The paper proves the theorem by general arguments and by finite computations that are specified in its Appendix A.
The two other directories check it in two separate ways.

* **The kit** recomputes the finite facts with ordinary programs: three separately written implementations of the
  upper-bound computations, a factor-by-factor check of the extremal word, and negative controls. It needs Python 3
  and a C++17 compiler. See [`kit/README.md`](kit/README.md) and Appendix C of the paper.
* **The Lean development** proves the theorem itself from the definitions. The statement occupies two short files,
  [`lean/Zimin/Words.lean`](lean/Zimin/Words.lean) (definitions) and [`lean/Zimin/Main.lean`](lean/Zimin/Main.lean):

  ```lean
  theorem longest_Z4_free_binary_word :
      (∃ w : Word, w.length = 18614 ∧ MorphicFree 4 w) ∧
        (∀ w : Word, MorphicFree 4 w → w.length ≤ 18614)

  theorem f_4_2 :
      (∀ w : Word, w.length = 18615 → ∃ v, MorphicInstance 4 v ∧ Factor v w) ∧
        ∀ m : ℕ, (∀ w : Word, w.length = m → ∃ v, MorphicInstance 4 v ∧ Factor v w) → 18615 ≤ m
  ```

  All computations of the formal proof are carried out by the kernel of Lean: there is no `native_decide` and no
  `sorry`, and the two theorems depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
  The proof was also checked by a second kernel, written independently of Lean (nanoda, in Rust). See
  [`lean/README.md`](lean/README.md), [`lean/INDEPENDENT_CHECK.md`](lean/INDEPENDENT_CHECK.md) and Sections 8.2,
  8.3 and Appendix D of the paper.

The two checks concern the same objects: the last stage of the kit reads the finite data stored in the Lean sources
(the 139834 arcs of the graph, the two potential tables, the cut and the word of length 18614) and finds them equal to
the data of the kit.

## Use of AI systems

The mathematics, the programs, the formal proof and the text were developed with intensive use of large language
models; Section 8.5 of the paper says which systems did what. The theorem does not rest on trust in them: the
arguments are written out in the paper, and the formal proof is checked by two kernels.

## Licences

The programs and the Lean sources are distributed under the Apache License 2.0 ([`LICENSE`](LICENSE)); the text of
the paper and the data under the Creative Commons Attribution 4.0 International licence. See
[`LICENSES.md`](LICENSES.md).

## How to cite

Please cite the preprint for the mathematical result. If you use the verification kit or the Lean proof, also identify the [release](https://github.com/Gruznov/zimin-f42/releases/tag/v2.5) you used. See [`CITATION.cff`](CITATION.cff) for citation metadata.

```bibtex
@misc{gruznov2026binary,
  author        = {Gruznov, Mikhail},
  title         = {Binary words avoiding the fourth {Zimin} pattern: the exact threshold {$f(4,2)=18615$}},
  howpublished  = {{arXiv}:2612.15624 [math.CO]},
  year          = {2026},
  eprint        = {2612.15624},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  doi           = {10.48550/arXiv.2612.15624},
  url           = {https://arxiv.org/abs/2612.15624}
}
```
