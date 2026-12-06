import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P03

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked12 : checkWindow anchor 3072 256 (c12 ++ [true, false, true, true, false, true, false, false, false, false, false, false, true, true, true, true, false, false, true, false, true, false, false, false, false]) = true := by decide +kernel

theorem checked13 : checkWindow anchor 3328 256 (c13 ++ [false, false, true, false, true, false, false, false, false, false, true, true, true, true, true, true, false, false, true, true, false, false, true, false, true]) = true := by decide +kernel

theorem checked14 : checkWindow anchor 3584 256 (c14 ++ [true, false, false, true, true, false, false, true, true, false, false, false, false, false, false, true, true, true, true, true, false, false, true, false, true]) = true := by decide +kernel

theorem checked15 : checkWindow anchor 3840 256 (c15 ++ [false, true, true, true, false, true, false, true, true, false, false, false, false, false, true, true, true, false, true, false, true, true, false, false, false]) = true := by decide +kernel

end Zimin.F42.Lower
