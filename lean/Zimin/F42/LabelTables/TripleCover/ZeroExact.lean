import Zimin.F42.LabelTables.TripleCover.Leading.Compose
import Zimin.F42.LabelTables.TripleCover.ZeroParents.All
import Zimin.F42.LabelTables.TableFacts
import Zimin.F42.LabelTables.RFamily.Realization

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables
open Words Z3Full

open LabelDictionary (labelOf)

private theorem trip_cover_dict_len : (LabelDictionary.Trie.words LabelDictionary.Dict.dict).length = 3502 :=
  LabelDictionary.Dict.labels_length

private theorem mem_tripList_of_triple : ∀ (a b : Fin 3502) (lam : ℕ),
    Triple (labelOf a) (labelOf b) lam → (a.val, b.val, lam) ∈ tripList := by
  refine TripleCover.Leading.forward_from_zero_parents ?_ ?_
  · rintro ⟨i, j, d⟩ hx
    obtain ⟨hi, hj⟩ := trip_bounds (i, j, d) hx
    let a : Fin 3502 := ⟨i, hi⟩
    let b : Fin 3502 := ⟨j, hj⟩
    exact ⟨a, b, rfl, rfl, triple_of_mem_tripList a b d hx⟩
  · exact TripleCover.ZeroParents.all_cuts Z3Tree.CountFull.len_all

theorem triple_iff : ∀ (a b : Fin 3502) (lam : ℕ),
    Triple (labelOf a) (labelOf b) lam ↔ (a.val, b.val, lam) ∈ tripList := by
  intro a b lam
  exact ⟨mem_tripList_of_triple a b lam, triple_of_mem_tripList a b lam⟩
theorem triples_exact : ∃ l : List (Word × Word × ℕ), l.Nodup ∧ l.length = 77016 ∧
    ∀ y z lam, Triple y z lam ↔ (y, z, lam) ∈ l := by
  refine ⟨tripList.map (fun x => ((LabelDictionary.Trie.words LabelDictionary.Dict.dict).getD x.1 [], (LabelDictionary.Trie.words LabelDictionary.Dict.dict).getD x.2.1 [], x.2.2)), ?_, ?_, ?_⟩
  · refine map_nodup LabelDictionary.Dict.labels_nodup tripList_nodup ?_
    intro x hx
    rw [trip_cover_dict_len]
    exact trip_bounds x hx
  · rw [List.length_map, tripList_length]
  · intro y z lam
    constructor
    · intro h
      obtain ⟨a, b, rfl, rfl⟩ := triple_labels y z lam h
      exact List.mem_map.mpr ⟨(a.val, b.val, lam), (triple_iff a b lam).mp h, rfl⟩
    · intro h
      obtain ⟨x, hx, he⟩ := List.mem_map.mp h
      obtain ⟨h1, h2⟩ := trip_bounds x hx
      have hT := (triple_iff ⟨x.1, h1⟩ ⟨x.2.1, h2⟩ x.2.2).mpr hx
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact hT
end Zimin.F42.LabelTables
