import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P02

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked08 : checkWindow anchor 2048 256 (c08 ++ [false, true, false, false, true, false, false, true, true, true, false, false, false, false, true, true, false, true, true, false, true, false, false, true, false]) = true := by decide +kernel

theorem checked09 : checkWindow anchor 2304 256 (c09 ++ [true, true, false, false, true, true, false, true, false, true, false, false, false, false, true, true, true, false, false, true, true, false, true, false, true]) = true := by decide +kernel

theorem checked10 : checkWindow anchor 2560 256 (c10 ++ [false, true, false, false, true, true, true, true, true, false, false, false, false, false, false, true, true, false, true, true, false, true, false, false, true]) = true := by decide +kernel

theorem checked11 : checkWindow anchor 2816 256 (c11 ++ [false, false, false, false, false, true, false, true, true, false, false, true, true, false, false, false, false, false, false, true, true, true, true, false, true]) = true := by decide +kernel

end Zimin.F42.Lower
