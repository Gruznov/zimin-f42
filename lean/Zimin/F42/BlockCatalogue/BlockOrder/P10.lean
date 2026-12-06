import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P10

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span10 : RowSpan seg040960 ⟨2658, 4693, 15, [329, 1191, 2658, 3426]⟩ ⟨2946, 6832, 23, [123, 1039, 1106, 1964, 2946, 3330]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
