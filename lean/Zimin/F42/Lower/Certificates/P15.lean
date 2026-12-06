import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P15

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked60 : checkWindow anchor 15360 256 (c60 ++ [false, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, true, true, false, true, true, false, false, true, true]) = true := by decide +kernel

theorem checked61 : checkWindow anchor 15616 256 (c61 ++ [false, false, true, true, false, false, true, false, true, false, true, true, false, false, false, false, false, false, true, true, true, true, true, true, false]) = true := by decide +kernel

theorem checked62 : checkWindow anchor 15872 256 (c62 ++ [true, true, false, true, true, false, true, true, false, false, true, false, true, false, true, true, true, true, true, true, false, false, false, false, false]) = true := by decide +kernel

theorem checked63 : checkWindow anchor 16128 256 (c63 ++ [true, true, true, false, false, false, false, true, true, false, true, false, false, true, true, true, false, false, false, false, false, false, true, true, false]) = true := by decide +kernel

end Zimin.F42.Lower
