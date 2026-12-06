import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P08

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked32 : checkWindow anchor 8192 256 (c32 ++ [false, true, true, false, false, false, false, false, false, true, false, true, false, true, true, true, true, true, true, false, false, true, false, false, true]) = true := by decide +kernel

theorem checked33 : checkWindow anchor 8448 256 (c33 ++ [true, true, true, true, false, false, false, false, true, false, true, false, true, true, true, true, true, false, false, true, true, false, false, true, false]) = true := by decide +kernel

theorem checked34 : checkWindow anchor 8704 256 (c34 ++ [true, true, true, false, true, false, true, false, false, false, true, true, true, true, false, true, false, true, false, false, false, false, false, false, true]) = true := by decide +kernel

theorem checked35 : checkWindow anchor 8960 256 (c35 ++ [false, false, true, true, false, false, true, true, false, false, true, false, true, false, true, true, true, false, false, true, true, false, false, true, true]) = true := by decide +kernel

end Zimin.F42.Lower
