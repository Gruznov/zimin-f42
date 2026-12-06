import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P00

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked00 : checkWindow anchor 0 256 (c00 ++ [false, true, true, false, true, false, true, false, false, false, false, false, true, true, true, false, false, true, true, false, false, true, true, false, true]) = true := by decide +kernel

theorem checked01 : checkWindow anchor 256 256 (c01 ++ [false, false, false, false, false, true, false, true, true, false, true, true, true, false, false, false, false, false, true, false, true, false, false, true, true]) = true := by decide +kernel

theorem checked02 : checkWindow anchor 512 256 (c02 ++ [true, true, true, true, false, true, false, false, true, false, false, false, false, false, true, true, true, true, true, false, true, true, false, true, true]) = true := by decide +kernel

theorem checked03 : checkWindow anchor 768 256 (c03 ++ [true, true, false, true, true, false, true, true, true, true, false, false, false, false, false, false, true, false, false, true, false, false, true, true, false]) = true := by decide +kernel

end Zimin.F42.Lower
