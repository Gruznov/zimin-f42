import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P05

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span05 : RowSpan seg020480 ⟨1233, 4565, 25, [126, 1063, 1233, 2009, 3011, 3336]⟩ ⟨1521, 5842, 14, [1521, 2340, 2819, 3434]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
