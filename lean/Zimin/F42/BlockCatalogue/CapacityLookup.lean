import Zimin.F42.BlockCatalogue.CapacityTable

/-! An executable lookup for the search: the default capacity is 2 with ten exceptional ranks. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

def capAt : ℕ → ℕ
  | 0 | 3501 => 8
  | 675 | 882 | 1455 | 1662 | 1839 | 2046 | 2619 | 2826 => 4
  | _ => 2

theorem kapList_by_rank : kapList = (List.range 3502).map capAt := by decide +kernel

theorem capAt_ok (i : ℕ) (hi : i < 3502) : κN dict (dict.lab i) = capAt i := by
  unfold κN
  rw [dict.rk_lab i hi, kapList_by_rank, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [List.getElem?_eq_getElem (show i < (List.range 3502).length by simpa using hi)]

end Zimin.F42.BlockCatalogue
