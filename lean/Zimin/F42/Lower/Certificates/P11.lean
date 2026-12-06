import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P11

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked44 : checkWindow anchor 11264 256 (c44 ++ [false, false, true, true, false, false, true, true, true, true, true, false, true, false, false, false, false, false, false, true, true, false, false, true, true]) = true := by decide +kernel

theorem checked45 : checkWindow anchor 11520 256 (c45 ++ [true, false, true, false, true, true, true, true, true, false, false, true, true, false, false, true, true, false, false, false, false, true, false, true, true]) = true := by decide +kernel

theorem checked46 : checkWindow anchor 11776 256 (c46 ++ [false, false, true, true, false, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true, false, false, true, true, false]) = true := by decide +kernel

theorem checked47 : checkWindow anchor 12032 256 (c47 ++ [false, false, true, false, false, true, true, true, true, false, true, true, false, true, true, false, false, false, false, false, false, true, false, false, true]) = true := by decide +kernel

end Zimin.F42.Lower
