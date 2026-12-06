import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P06

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span06 : RowSpan seg024576 ⟨1521, 6300, 27, [1521, 2340, 2798, 3433]⟩ ⟨1800, 5245, 29, [245, 567, 1743, 1800, 3058, 3249]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
