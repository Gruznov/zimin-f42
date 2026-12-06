import Zimin.F42.LabelTables.TripleCover.Leading.Bits
import Zimin.F42.LabelTables.Rank

namespace Zimin.F42.LabelTables.TripleCover.Leading
open Words
open LabelDictionary (labelOf)

/-- Exactly the parent orientation to be checked numerically. No evidence
is requested about a boundary pair whose free parent starts with one. -/
def ZeroParentCover : Prop :=
  ∀ B z, (B,z) ∈ LabelDictionary.boundaryEntries → B.dropLast.head? = some false →
  ∀ dest, RTrie.find rdict z = some dest → ∀ src ∈ RTrie.collect rdict B.dropLast,
    (src.1, dest.1, B.length - z.length + 1) ∈ tripList

private theorem annotation (i : Fin 3502) :
    RTrie.find rdict (labelOf i) = some (i.val, gTab i, tTab i) := by
  have bound : i.val < LabelDictionary.labels.length := by
    rw [LabelDictionary.labels_length]
    exact i.isLt
  simpa only [Nat.zero_add] using annChk_find _ _ _ 0 Rank.ann_ok i.val bound

/-- The representative coverage required by the finite half-table argument. -/
theorem covered_canonical (cover : ZeroParentCover) (a b : Fin 3502) (lam : ℕ)
    (side : Canonical a.val) (h : Triple (labelOf a) (labelOf b) lam) : (a.val,b.val,lam) ∈ tripList := by
  obtain ⟨hy, B, hB, hz, rfl, pre, short⟩ := h
  have hzero := (parent_bit a pre short).trans (congrArg some ((rank_zero _).mpr side))
  have hsrc := annotation a
  obtain ⟨c, u, he⟩ : ∃ c u, labelOf a = c :: u := by
    cases hw : labelOf a with
    | nil => exact absurd hw (instance_nonempty hy.1)
    | cons c u => exact ⟨c, u, rfl⟩
  rw [he] at pre short hsrc
  have sub : u <+: B.dropLast := List.prefix_of_prefix_length_le pre (List.dropLast_prefix B)
    (by rw [List.length_dropLast]; simp only [List.tail_cons] at short; omega)
  exact cover B _ ((LabelDictionary.boundary_pairs B _).mpr ⟨hB, hz⟩) hzero _ (annotation b) _ (collect_complete hsrc sub)
end Zimin.F42.LabelTables.TripleCover.Leading
