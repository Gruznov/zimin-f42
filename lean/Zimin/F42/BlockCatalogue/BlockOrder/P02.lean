import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P02

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span02 : RowSpan seg008192 ⟨390, 4707, 33, [390, 892, 1205, 1869, 2663, 3293]⟩ ⟨662, 3878, 20, [376, 662, 1357, 1834, 2781, 3464]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
