import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P12

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span12 : RowSpan seg049152 ⟨3185, 5398, 34, [156, 1073, 1436, 1896, 3043, 3185]⟩ ⟨3379, 6881, 13, [184, 557, 1471, 2206, 2464, 3379]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
