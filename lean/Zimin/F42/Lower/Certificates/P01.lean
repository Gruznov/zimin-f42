import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P01

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked04 : checkWindow anchor 1024 256 (c04 ++ [true, true, false, false, true, true, false, false, false, false, true, true, true, true, true, true, false, true, true, false, false, true, true, false, false]) = true := by decide +kernel

theorem checked05 : checkWindow anchor 1280 256 (c05 ++ [true, true, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, true, true, true, false, false, true, true, false]) = true := by decide +kernel

theorem checked06 : checkWindow anchor 1536 256 (c06 ++ [false, false, true, false, false, false, false, false, true, true, true, false, true, true, false, true, true, false, false, true, false, false, true, false, false]) = true := by decide +kernel

theorem checked07 : checkWindow anchor 1792 256 (c07 ++ [false, true, true, true, true, true, false, true, false, false, true, true, false, false, false, true, true, true, true, true, false, true, false, false, true]) = true := by decide +kernel

end Zimin.F42.Lower
