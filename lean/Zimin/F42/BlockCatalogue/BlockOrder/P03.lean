import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P03

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span03 : RowSpan seg012288 ⟨662, 4164, 18, [376, 662, 1357, 1834, 2781, 3464]⟩ ⟨942, 6132, 17, [109, 942, 1104, 2630]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
