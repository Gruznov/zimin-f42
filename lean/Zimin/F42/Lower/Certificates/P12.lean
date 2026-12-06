import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P12

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked48 : checkWindow anchor 12288 256 (c48 ++ [true, true, false, false, false, false, true, false, false, true, false, false, true, true, true, true, true, true, false, true, true, false, false, false, false]) = true := by decide +kernel

theorem checked49 : checkWindow anchor 12544 256 (c49 ++ [true, true, true, true, false, false, true, true, false, true, true, false, true, false, false, false, false, false, true, true, true, true, false, false, true]) = true := by decide +kernel

theorem checked50 : checkWindow anchor 12800 256 (c50 ++ [true, false, false, true, false, false, false, false, false, true, true, false, true, false, true, false, false, true, true, true, true, false, true, true, false]) = true := by decide +kernel

theorem checked51 : checkWindow anchor 13056 256 (c51 ++ [false, true, true, true, false, false, false, true, false, false, true, false, false, true, true, true, true, true, false, true, true, false, true, false, false]) = true := by decide +kernel

end Zimin.F42.Lower
