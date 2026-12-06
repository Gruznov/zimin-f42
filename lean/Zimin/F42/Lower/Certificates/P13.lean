import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P13

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked52 : checkWindow anchor 13312 256 (c52 ++ [false, true, false, false, true, false, false, false, false, true, true, false, true, true, false, false, true, false, false, true, true, true, false, true, true]) = true := by decide +kernel

theorem checked53 : checkWindow anchor 13568 256 (c53 ++ [true, true, false, true, true, false, false, false, true, false, false, true, true, true, true, true, false, true, true, false, true, true, false, false, false]) = true := by decide +kernel

theorem checked54 : checkWindow anchor 13824 256 (c54 ++ [false, true, true, false, true, true, false, true, true, true, false, false, true, false, false, true, false, false, false, false, false, true, true, false, true]) = true := by decide +kernel

theorem checked55 : checkWindow anchor 14080 256 (c55 ++ [true, false, true, true, true, false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, false, true, true, false, true]) = true := by decide +kernel

end Zimin.F42.Lower
