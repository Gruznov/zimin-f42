import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P01

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span01 : RowSpan seg004096 ⟨193, 6881, 26, [193, 560, 1537, 2395, 2467, 3379]⟩ ⟨390, 4644, 34, [390, 887, 1142, 1865, 2641, 3292]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
