import Zimin.F42.BlockCatalogue.ReturnData.All
import Zimin.F42.BlockCatalogue.RetGlobal

/-! The canonical tables of distances and first returns. Each loop is the
numeric encoding of the unique loop in the word-level semantics. -/
namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

def distList : List ReturnRows := ReturnData.all.raw
def retList : List ReturnRows := ReturnData.all.first
def retLookup : ℕ → ReturnRows := ReturnData.all.lookup

/-- At every rank below 3502 the lookup `retLookup` used by the search returns the entry of the table `retList`. -/
theorem retLookup_eq (i : ℕ) (hi : i < 3502) : retLookup i = retList.getD i [] :=
  ReturnData.all_checked.lookup_eq i hi

theorem ret_complete : ∀ z, FactorMinimal3 z → ∀ d T, Ret z d → IsLoop z d T →
    (d, T.map (encT dict)) ∈ retList.getD (dict.rk z) [] :=
  ReturnData.all_checked.ret_complete

theorem ret_sound : ∀ i, i < 3502 → ∀ p ∈ retList.getD i [],
    ∃ T, Ret (dict.lab i) p.1 ∧ IsLoop (dict.lab i) p.1 T ∧ T.map (encT dict) = p.2 :=
  ReturnData.all_checked.ret_sound

theorem dist_iff : ∀ i, i < 3502 → ∀ d, Dist (dict.lab i) d ↔ d ∈ (distList.getD i []).map Prod.fst :=
  ReturnData.all_checked.dist_iff

theorem ret_iff : ∀ i, i < 3502 → ∀ d, Ret (dict.lab i) d ↔ d ∈ (retList.getD i []).map Prod.fst :=
  ReturnData.all_checked.ret_iff

theorem loops_nodup : ∀ i, i < 3502 → ((distList.getD i []).map Prod.fst).Nodup ∧
    ((retList.getD i []).map Prod.fst).Nodup := ReturnData.all_checked.loops_nodup

theorem loops_counts : distList.length = 3502 ∧ retList.length = 3502 ∧
    (distList.map List.length).sum = 11366 ∧ (retList.map List.length).sum = 11338 :=
  ⟨ReturnData.all_checked.raw_size, ReturnData.all_checked.first_size,
    ReturnData.all_checked.dist_count, ReturnData.all_checked.ret_count⟩

theorem dist_loop_sound : ∀ i, i < 3502 → ∀ p ∈ distList.getD i [],
    ∃ T, IsLoop (dict.lab i) p.1 T ∧ T.map (encT dict) = p.2 := ReturnData.all_checked.dist_loop_sound

theorem ret_all_complete : RetCompleteOn dict (List.range 3502) retLookup :=
  ReturnData.all_checked.lookup_complete

end Zimin.F42.BlockCatalogue
