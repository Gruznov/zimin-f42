import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P00

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span00 : RowSpan seg000000 ⟨0, 3502, 7, [0]⟩ ⟨193, 6878, 27, [193, 497, 1536, 2394, 2445, 3376]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
