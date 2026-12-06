import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P05

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked20 : checkWindow anchor 5120 256 (c20 ++ [false, false, true, true, true, false, false, true, true, false, false, true, false, false, false, false, true, true, true, true, true, true, false, false, true]) = true := by decide +kernel

theorem checked21 : checkWindow anchor 5376 256 (c21 ++ [true, false, false, false, false, true, false, true, false, true, true, false, false, true, true, false, false, true, true, true, false, false, false, false, false]) = true := by decide +kernel

theorem checked22 : checkWindow anchor 5632 256 (c22 ++ [true, true, false, true, true, false, false, true, true, false, false, false, false, false, true, true, true, true, true, false, true, true, false, false, true]) = true := by decide +kernel

theorem checked23 : checkWindow anchor 5888 256 (c23 ++ [true, false, false, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, false, true, true, true, true, false]) = true := by decide +kernel

end Zimin.F42.Lower
