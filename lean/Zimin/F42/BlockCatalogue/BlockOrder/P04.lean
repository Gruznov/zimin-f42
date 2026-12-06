import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P04

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span04 : RowSpan seg016384 ⟨943, 3765, 32, [263, 943, 1110, 1916, 2631, 3271]⟩ ⟨1233, 4560, 21, [125, 1058, 1233, 2009, 3006, 3314]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
