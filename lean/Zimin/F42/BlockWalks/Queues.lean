import Zimin.F42.BlockWalks.Blocks

/-!
# The queues of a word (paper, Definition 4.10)

Positions are from `0`, as in `Blocks`: the paper's link `m` is the position `m - 1`, and the paper's `τ_k`,
`2 ≤ k ≤ r`, is `tau L (k - 1)`. Translated, the paper's arrival queue `ρ_m` of link `m` is the list of the `τ` of the
positions `q` with `m - 1 < q < J(m - 1)`, flagged by `prv(q) < m - 1`; the departure queue `σ_m` takes the positions
`m - 1 < q < J(m)`, flagged by `prv(q) < m`. Here they are `arrQ L p` and `depQ L p` of the position `p = m - 1`.

A triple is `(source, target, advance) : Word × Word × ℕ`; a flagged triple is a triple with a flag `Bool`; a queue (as
data) is a list of flagged triples (`Queue`; Definition 4.11 adds its conditions).
-/

namespace Zimin.F42.BlockWalks
open Words

/-- A triple `(y, z, λ)`: source, target, advance. -/
abbrev Tri := Word × Word × ℕ

/-- A list of flagged triples. -/
abbrev Queue := List (Tri × Bool)

/-- The triple `τ` of position `k ≥ 1`: the label of `k - 1`, the label of `k` and the advance of `k` (`tau_eq`). -/
def tau (L : List Link) (k : ℕ) : Tri :=
  ((L[k - 1]?.map Link.z).getD [], (L[k]?.map Link.z).getD [], (L[k]?.map Link.adv).getD 0)

/-- `[prv(k) exists and prv(k) < c]`. -/
def prvBefore (L : List Link) (k c : ℕ) : Bool :=
  match prv L k with
  | some i => decide (i < c)
  | none => false

/-- Definition 4.10: the arrival queue of position `m`: the `τ` of the positions `k` with `m < k < J(m)`, each flagged
by `prv(k) < m`. -/
def arrQ (L : List Link) (m : ℕ) : Queue :=
  (List.range' (m + 1) (J L m - (m + 1))).map fun k => (tau L k, prvBefore L k m)

/-- Definition 4.10: the departure queue of position `m`: the `τ` of the positions `k` with `m < k < J(m + 1)`, each
flagged by `prv(k) ≤ m`. -/
def depQ (L : List Link) (m : ℕ) : Queue :=
  (List.range' (m + 1) (J L (m + 1) - (m + 1))).map fun k => (tau L k, prvBefore L k (m + 1))

/-- Definition 4.10: the arrival flag of position `m`: `prv(m)` exists. -/
def arrFlag (L : List Link) (m : ℕ) : Bool := (prv L m).isSome

theorem tau_eq {L : List Link} {k : ℕ} (hk0 : 0 < k) (hk : k < L.length) :
    tau L k = (L[k - 1].z, L[k].z, L[k].adv) := by
  simp [tau, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (show k - 1 < L.length by omega)]

/-- The flag `prv(k) < c` says that `k = nxt(i)` for a position `i < c`. -/
theorem prvBefore_iff {L : List Link} {k c : ℕ} : prvBefore L k c = true ↔ ∃ i, i < c ∧ nxt L i = some k := by
  unfold prvBefore
  cases hp : prv L k with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro i _ hi
    rw [prv_eq_some_iff.mpr hi] at hp; cases hp
  | some i =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h; exact ⟨i, h, prv_eq_some_iff.mp hp⟩
    · rintro ⟨i', hi', h'⟩
      have := prv_eq_some_iff.mpr h'; rw [hp] at this; cases this; exact hi'

/-- The departure queue of position `m` is empty exactly when the paper's `m + 1` is a cut point. -/
theorem depQ_eq_nil_iff {L : List Link} {m : ℕ} (hm : m < L.length) : depQ L m = [] ↔ IsCut L (m + 1) := by
  have := (J_spec L (m + 1)).2.1
  simp only [depQ, List.map_eq_nil_iff, List.range'_eq_nil_iff, IsCut]
  omega

/-- If `prv(k) = i ≤ m < k`, then `k < J(m + 1)`: the triple of `k` is in the departure queue of `m`. -/
theorem prv_lt_J {L : List Link} {i k m : ℕ} (hp : prv L k = some i) (him : i ≤ m) : k < J L (m + 1) := by
  have := (J_spec L (m + 1)).2.2 i k (by omega) (prv_eq_some_iff.mp hp); omega

end Zimin.F42.BlockWalks
