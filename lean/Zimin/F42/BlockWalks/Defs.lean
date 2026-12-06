import Zimin.F42.Semantics

/-!
# The scan of a binary word — definitions (paper, Definitions 3.5 and 3.10)

Positions are zero-based and intervals half-open. The paper's link `(p, s, e)` of a word `W`, with
`1 ≤ p ≤ s ≤ e ≤ |W|`, is the Lean link `⟨p - 1, s - 1, e, z⟩`; the paper's factor `W[a..b]` is `seg W (a - 1) b`.
The advance `s - p + 1` is the same number in both numberings. Labels are the minimal `Z₃`-instances
(`FactorMinimal3`, the set `𝒵 = 𝓜₃` of Lemma 3.2); `ShortestSuffix3 B z` says `z = lab(B)`.
-/

namespace Zimin.F42.BlockWalks
open Words

/-- The factor of `W` on the half-open interval `[a, b)`, the paper's `W[a+1..b]`. -/
def seg (W : Word) (a b : ℕ) : Word := (W.take b).drop a

/-- A link: the restart position `p` and the occurrence `[s, e)` of its label `z`. -/
structure Link where
  p : ℕ
  s : ℕ
  e : ℕ
  z : Word
deriving DecidableEq

/-- The advance `λ = s - p + 1`. -/
def Link.adv (l : Link) : ℕ := l.s - l.p + 1

/-- The link read from the restart position `p` (Definition 3.5): `e` is the least end such that `W[p, e)` contains
`Z₃`, the label `z` is `lab(B)` for `B = W[p, e)`, that is, its shortest suffix that is a `Z₃`-instance, and the label
occupies `[s, e)`. -/
def FirstLink (W : Word) (p : ℕ) (l : Link) : Prop :=
  l.p = p ∧ l.e ≤ W.length ∧ Contains 3 (seg W p l.e) ∧ (∀ e, e < l.e → ¬ Contains 3 (seg W p e)) ∧
    ShortestSuffix3 (seg W p l.e) l.z ∧ l.s + l.z.length = l.e

/-- The links read from the restart position `p`: the reading stops when `W[p, |W|)` is `Z₃`-free; otherwise it reads
the link from `p` and restarts at `s + 1` (the paper's `p_{i+1} = s_i + 1`). -/
inductive ScanFrom (W : Word) : ℕ → List Link → Prop
  | stop {p : ℕ} : Free 3 (W.drop p) → ScanFrom W p []
  | link {p : ℕ} {l : Link} {L : List Link} : FirstLink W p l → ScanFrom W (l.s + 1) L → ScanFrom W p (l :: L)

/-- `L` is the scan of `W`: the links read from the first position (the paper's `p₁ = 1`). -/
def IsScan (W : Word) (L : List Link) : Prop := ScanFrom W 0 L

/-- The restart position after reading the links `L` from `p`. -/
def tailStart (p : ℕ) : List Link → ℕ
  | [] => p
  | l :: L => tailStart (l.s + 1) L

/-- The tail `W[p_{r+1}..N]` of the scan `L` of `W` (all of `W` when there is no link). -/
def tailWord (W : Word) (L : List Link) : Word := W.drop (tailStart 0 L)

/-- `d ∈ Per(z)`: `1 ≤ d ≤ |z| - 1` and `z[i] = z[i+d]` wherever both letters exist (zero-based `i + d < |z|`). -/
def Period (z : Word) (d : ℕ) : Prop :=
  1 ≤ d ∧ d + 1 ≤ z.length ∧ ∀ i, i + d < z.length → z[i]? = z[i + d]?

/-- `d ∈ Per(z) ∪ {|z|}`. -/
def Dist (z : Word) (d : ℕ) : Prop := Period z d ∨ d = z.length

/-- The sets of Definition 3.10 whose largest size is the capacity `κ(z)`: `D ⊆ {0, …, |z|}` with `0 ∈ D` and
`|a - b| ∈ Per(z) ∪ {|z|}` for distinct `a, b ∈ D`; a set is a list without repetitions. -/
def CapSet (z : Word) (D : List ℕ) : Prop :=
  D.Nodup ∧ 0 ∈ D ∧ (∀ a ∈ D, a ≤ z.length) ∧ ∀ a ∈ D, ∀ b ∈ D, a < b → Dist z (b - a)

/-- `k` is the size of such a set; `κ(z)` is the largest such `k`. -/
def Cap (z : Word) (k : ℕ) : Prop := ∃ D, CapSet z D ∧ D.length = k

end Zimin.F42.BlockWalks
