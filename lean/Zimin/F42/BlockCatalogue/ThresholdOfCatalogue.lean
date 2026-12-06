import Zimin.F42.BlockCatalogue.UpperOfCatalogue
import Zimin.F42.Lower.Witness

/-! The canonical catalogue coverage statement alone implies the exact morphic threshold. -/
namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42

theorem exact_threshold_of_catalogue (hC : CoversBlocks (κN dict)) : Lower.LeastUnavoidable 4 18615 :=
  Lower.exact_threshold_of_upper (upperGoal_of_catalogue hC)

end Zimin.F42.BlockCatalogue
