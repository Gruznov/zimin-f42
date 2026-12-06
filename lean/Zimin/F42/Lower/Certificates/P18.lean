import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P18

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked72 : checkWindow anchor 18432 182 (c72 ++ []) = true := by decide +kernel

end Zimin.F42.Lower
