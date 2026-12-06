import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P11

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span11 : RowSpan seg045056 ⟨2947, 3594, 37, [92, 1040, 1164, 1982, 2947, 3332]⟩ ⟨3185, 5393, 33, [155, 1051, 1432, 1891, 2980, 3185]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
