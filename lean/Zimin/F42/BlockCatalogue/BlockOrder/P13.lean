import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P13

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span13 : RowSpan seg053248 ⟨3379, 6881, 14, [187, 558, 1493, 2269, 2465, 3379]⟩ ⟨3501, 7003, 7, [3501]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
