import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P07

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span07 : RowSpan seg028672 ⟨1800, 5249, 32, [246, 567, 1747, 1800, 3062, 3261]⟩ ⟨2081, 6862, 18, [1645, 2081, 2888, 3360]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
