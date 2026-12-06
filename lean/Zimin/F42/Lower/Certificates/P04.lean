import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P04

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked16 : checkWindow anchor 4096 256 (c16 ++ [true, false, true, false, false, false, true, true, true, true, true, true, false, false, true, true, false, false, true, true, false, true, false, false, false]) = true := by decide +kernel

theorem checked17 : checkWindow anchor 4352 256 (c17 ++ [true, true, true, true, true, true, false, false, false, false, false, true, true, false, true, true, false, true, false, false, true, true, true, true, true]) = true := by decide +kernel

theorem checked18 : checkWindow anchor 4608 256 (c18 ++ [true, false, false, true, true, true, true, true, true, false, false, false, false, false, true, true, false, false, true, true, true, true, true, true, false]) = true := by decide +kernel

theorem checked19 : checkWindow anchor 4864 256 (c19 ++ [false, true, false, true, true, true, false, false, false, false, true, true, false, false, true, true, false, true, false, true, true, true, false, false, false]) = true := by decide +kernel

end Zimin.F42.Lower
