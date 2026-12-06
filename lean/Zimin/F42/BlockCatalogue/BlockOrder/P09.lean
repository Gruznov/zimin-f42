import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.LabelGraph.Pages.P09

set_option maxRecDepth 100000
namespace Zimin.F42.BlockCatalogue.BlockOrder
open Zimin.F42.LabelGraph

theorem span09 : RowSpan seg036864 ⟨2375, 6679, 22, [108, 939, 1530, 2375, 2822, 3177]⟩ ⟨2658, 3840, 21, [338, 1192, 2658, 3482]⟩ :=
  span_of_check (by decide +kernel)

end Zimin.F42.BlockCatalogue.BlockOrder
