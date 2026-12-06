import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P08

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span08 : RowSpan seg032768 ⟨2082, 5152, 17, [1650, 2082, 2950, 3349]⟩ ⟨2375, 6678, 26, [104, 923, 1530, 2375, 2801, 3176]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
