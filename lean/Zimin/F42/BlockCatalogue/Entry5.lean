import Zimin.F42.BlockCatalogue.Cover
import Zimin.F42.BlockCatalogue.Entry5Data

/-!
# BlockCatalogue example: the entry `labelOf 5`

The tables on the 21 arrival ranks of the search from rank `5` (data `D5`):
their words `w5`, their first returns with loops in ranks `rt5` (68 pairs, 368 triples), capacity `2` and the lengths of
the words. The kernel runs the search (`entry5_check`): 25 traces, distinct role sequences, the longest with twelve
roles, and the largest advances per key are the 25 rows `rows5` of the weighted graph (positions 53–77, source `5`).

`entry5_cover` takes a numbering `N` that gives the words `w5` on the 21 ranks (`hlab`), the completeness of the
first-return table on these labels (`hR : RetCompleteOn N A5 rt5`) and a capacity equal to `2` on them (`hκ`).
-/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

def A5 : List ℕ := D5.map (·.1)
def tab5 (i : ℕ) : Option (Word × List (ℕ × List NTri)) := (D5.find? fun e => e.1 = i).map (·.2)
def w5 (i : ℕ) : Word := ((tab5 i).map (·.1)).getD []
def rt5 (i : ℕ) : List (ℕ × List NTri) := ((tab5 i).map (·.2)).getD []
def kt5 (_ : ℕ) : ℕ := 2
def len5 (i : ℕ) : ℕ := (w5 i).length

theorem A5_eq : A5 = [5, 761, 762, 763, 764, 1663, 1666, 1669, 1672, 2123, 2124, 2125, 2126, 2827, 2837, 2847, 2857,
    3079, 3120, 3161, 3202] := rfl

theorem A5_lt : ∀ i ∈ A5, i < 3502 := by decide

/-- The word of rank `5`, its length and its first returns `18, 19, 20, 21`; 68 pairs and 368 triples in the table. -/
theorem data5 : w5 5 = [false, false, false, true, false, false, true, false, false, true, true, false, true, true,
    false, true, true, true, false, false, false] ∧ len5 5 = 21 ∧ (rt5 5).map (·.1) = [18, 19, 20, 21] ∧
    (A5.map fun i => (rt5 i).length).sum = 68 ∧ (A5.map fun i => ((rt5 i).map (·.2.length)).sum).sum = 368 := by
  decide

/-- The kernel runs the search from rank `5`: the rows and the statistics of the traces. -/
theorem entry5_check : checkFull A5 rt5 kt5 len5 5 rows5 (25, true, 12) = true := by decide +kernel

theorem check5 : checkOn A5 rt5 kt5 len5 5 rows5 = true := (checkFull_spec entry5_check).1

/-- 25 traces, distinct role sequences, the longest with twelve roles. -/
theorem stats5 : (nTracesOn A5 rt5 kt5 len5 5).map traceStats = some (25, true, 12) := (checkFull_spec entry5_check).2

/-- Every block walk with entry label `lab 5` has a row of the weighted graph at positions 53–77 with its key and
weight at least its advance, compared in `ℤ`, given the completeness `hR` of the first-return table and a capacity
equal to `2` on the 21 labels (`hκ`). -/
theorem entry5_cover (N : Numbering) (hlab : ∀ i ∈ A5, N.lab i = w5 i) (hR : RetCompleteOn N A5 rt5) (κ : Word → ℕ)
    (hκ : ∀ i ∈ A5, κ (N.lab i) = 2) {W : List Step} (h : IsBlockWalk κ (N.lab 5) W) :
    ∃ r ∈ rows5, RowKey N r (key (N.lab 5) W) ∧ (advance W : ℤ) ≤ r.weight :=
  cover_of_checkOn N A5_lt hR κ hκ (fun i hi => by rw [hlab i hi]; rfl) check5 h

/-- The block arcs of `G` with entry `in(lab 5)`: endpoints and label set of a row, given `hR` and `hκ`. -/
theorem entry5_keys (N : Numbering) (hlab : ∀ i ∈ A5, N.lab i = w5 i) (hR : RetCompleteOn N A5 rt5) (κ : Word → ℕ)
    (hκ : ∀ i ∈ A5, κ (N.lab i) = 2) {b : Word} {S : Word → Prop} (hk : (GArc.block (N.lab 5) b S).IsArc κ) :
    ∃ r ∈ rows5, (GArc.block (N.lab 5) b S).src = .inn (N.lab r.src) ∧
      (GArc.block (N.lab 5) b S).dst = .out (N.lab (r.dst - 3502)) ∧
      ∀ u, (GArc.block (N.lab 5) b S).labels u ↔ ∃ i ∈ r.labels, N.lab i = u := by
  obtain ⟨r, hr, hrk⟩ := keys_of_checkOn N A5_lt hR κ hκ (fun i hi => by rw [hlab i hi]; rfl) check5 hk
  exact ⟨r, hr, rowKey_block N hrk⟩

end Zimin.F42.BlockCatalogue
