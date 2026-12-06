import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P16

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked64 : checkWindow anchor 16384 256 (c64 ++ [true, false, true, true, false, true, true, true, true, true, false, false, false, false, true, false, false, true, false, true, true, false, true, true, true]) = true := by decide +kernel

theorem checked65 : checkWindow anchor 16640 256 (c65 ++ [false, true, true, true, true, true, true, false, false, false, false, false, false, true, false, false, true, true, false, false, true, true, false, false, false]) = true := by decide +kernel

theorem checked66 : checkWindow anchor 16896 256 (c66 ++ [false, false, true, true, false, false, true, true, true, true, true, true, false, false, false, false, false, true, false, true, true, true, true, true, false]) = true := by decide +kernel

theorem checked67 : checkWindow anchor 17152 256 (c67 ++ [false, false, false, false, false, true, false, true, true, false, false, true, true, true, true, false, false, false, false, false, false, true, false, true, true]) = true := by decide +kernel

end Zimin.F42.Lower
