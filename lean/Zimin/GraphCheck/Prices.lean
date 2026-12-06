import Zimin.Data.Tables

namespace Zimin.GraphCheck.Prices
open Zimin.Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- The sums of all resource prices of the two tables: the price terms of `phi`. -/
theorem price0 : (List.ofFn (fun t : Fin d0.price.size => d0.price.get t.val)).sum = 18006 := by decide
theorem price1 : (List.ofFn (fun t : Fin d1.price.size => d1.price.get t.val)).sum = 1842830977635 := by decide
end Zimin.GraphCheck.Prices
