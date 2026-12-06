import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P07

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked28 : checkWindow anchor 7168 256 (c28 ++ [true, false, true, false, true, true, true, true, true, true, false, false, false, true, true, false, false, true, true, false, true, false, true, true, true]) = true := by decide +kernel

theorem checked29 : checkWindow anchor 7424 256 (c29 ++ [true, false, false, false, true, true, false, true, false, false, true, false, false, true, true, true, false, false, false, false, false, false, true, true, false]) = true := by decide +kernel

theorem checked30 : checkWindow anchor 7680 256 (c30 ++ [true, true, true, true, true, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, true, true, true]) = true := by decide +kernel

theorem checked31 : checkWindow anchor 7936 256 (c31 ++ [false, false, true, false, false, false, false, false, true, true, true, true, false, false, true, true, false, true, false, false, false, false, true, true, true]) = true := by decide +kernel

end Zimin.F42.Lower
