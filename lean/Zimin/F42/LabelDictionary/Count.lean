import Zimin.F42.LabelDictionary.Lemmas
import Zimin.F42.Z3Tree.CountFull

/-!
# Boundary and dictionary — Count: the boundary as a set and its count on the full closure

Both follow from `FullTree.completeFull`, `CountFull.wordsFull_nodup` and `CountFull.wordsFull_counts 0` by the general
lemmas of `Lemmas`: no computation over the 77 382 boundary words.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.Count
open Words Z3Full Z3Tree.SemFull

theorem free_iff : ∀ v : Word, Free 3 v ↔ v ∈ wordsFull :=
  Z3Tree.FullTree.completeFull
theorem prefix_closed : ∀ u c, u ++ [c] ∈ wordsFull → u ∈ wordsFull :=
  fun u c h => (free_iff u).mp (free_prefix ((free_iff _).mpr h) (List.prefix_append u [c]))
theorem one_empty : (wordsFull.filter fun v => v.length = 0).length = 1 :=
  (Z3Tree.CountFull.wordsFull_counts 0 (by omega)).trans (by decide)
def bWords : List Word := (extensions wordAt3 77381).filter fun L => decide (L ∉ wordsFull)
theorem boundary_ext : ∀ L : Word, Boundary3 L ↔ ∃ k b, k < 77381 ∧ L = wordAt3 k ++ [b] ∧ L ∉ wordsFull :=
  boundary_iff wordAt3 77381 wordsFull rfl free_iff
theorem bWords_mem : ∀ L : Word, L ∈ bWords ↔ Boundary3 L :=
  mem_boundaryWords wordAt3 77381 wordsFull rfl free_iff
theorem bWords_nodup : bWords.Nodup :=
  (extensions_nodup wordAt3 77381 Z3Tree.CountFull.wordsFull_nodup).filter _
theorem bWords_length : bWords.length = 77382 :=
  ext_count wordAt3 77381 wordsFull rfl Z3Tree.CountFull.wordsFull_nodup prefix_closed one_empty
end Zimin.F42.LabelDictionary.Count
