import Zimin.F42.LabelDictionary.Pairs
import Zimin.F42.LabelDictionary.Minimal

/-!
# Boundary and dictionary — Dictionary: the canonical dictionary of the minimal labels

No data: every fact about the 3502 words comes from `Dict`, `Parts`
(the literal parts and the attained lengths), `Minimal` (the check (S) of all parts) and `Pairs` (the exact boundary
pairs and the check (C)); the reasoning is in `Assembly`.

* `labels`, `labelOf` — the dictionary in the order `WLex` and its numbering by `Fin 3502`.
* `boundary_label_mem` (uniqueness `boundary_label_unique` is in `Pairs`); `labels_exact`; `labels_sorted`,
  `labels_nodup`, `labels_length`, `labels_len_bounds`, `labels_len_attained`; `contains_iff_label`;
  `labelOf_strictMono`, `labelOf_injective`, `labelOf_minimal`, `labelOf_covers`; `labelOf_unique`.
-/

set_option maxRecDepth 100000
namespace Zimin.F42.LabelDictionary
open Words Z3Full

/-- The 3502 minimal labels in the order `WLex`. -/
def labels : List Word := Dict.labels

/-- The canonical numbering of the labels. -/
def labelOf (i : Fin 3502) : Word := labels.getD i.val []

/-! ## Length, order, no repetitions, lengths of the labels -/

theorem labels_length : labels.length = 3502 := Dict.labels_length

theorem labels_sorted : labels.Pairwise WLex := Dict.labels_sorted

theorem labels_nodup : labels.Nodup := Dict.labels_nodup

theorem labels_len_bounds : ∀ z ∈ labels, 7 ≤ z.length ∧ z.length ≤ 25 := by
  intro z hz
  have h := List.all_eq_true.mp Dict.labels_len z hz
  exact of_decide_eq_true h

theorem labels_len_attained :
    (labelOf ⟨0, by decide⟩).length = 7 ∧ (labelOf ⟨Parts.r25, Parts.r25_lt⟩).length = 25 :=
  ⟨Parts.len7, Parts.len25⟩

/-! ## The label of a boundary word, exactness of the list, containment of Z₃ -/

theorem boundary_label_mem : ∀ L z : Word, Boundary3 L → ShortestSuffix3 L z → z ∈ labels :=
  fun L z hL hz => boundary_cut_mem L z ((boundary_pairs L z).mpr ⟨hL, hz⟩)

theorem labels_exact : ∀ z : Word, z ∈ labels ↔ FactorMinimal3 z := by
  intro z
  constructor
  · exact Minimal.labels_minimal (free_wordAt3 Z3Tree.FullTree.free_all) z
  · intro hz
    exact boundary_label_mem z z (minimal_boundary hz) (minimal_self_shortest hz)

theorem contains_iff_label : ∀ w : Word, Contains 3 w ↔ ∃ z ∈ labels, Factor z w :=
  contains_iff_labels labels labels_exact

/-! ## The numbering -/

theorem labelOf_strictMono : ∀ i j : Fin 3502, i < j → WLex (labelOf i) (labelOf j) :=
  enum_strictMono labels_length labels_sorted labelOf (fun _ => rfl)

theorem labelOf_injective : Function.Injective labelOf :=
  enum_injective labelOf labelOf_strictMono

theorem labelOf_minimal : ∀ i, FactorMinimal3 (labelOf i) :=
  enum_minimal labels_length labels_exact labelOf (fun _ => rfl)

theorem labelOf_covers : ∀ z : Word, FactorMinimal3 z → ∃! i, labelOf i = z :=
  enum_covers labels_length labels_sorted labels_exact labelOf (fun _ => rfl)

theorem labelOf_unique : ∀ f : Fin 3502 → Word, (∀ i j, i < j → WLex (f i) (f j)) →
    (∀ z, FactorMinimal3 z ↔ ∃ i, f i = z) → f = labelOf :=
  fun f hf hc => enum_unique_fin labels_length labels_sorted labels_exact labelOf (fun _ => rfl) f hf hc
end Zimin.F42.LabelDictionary
