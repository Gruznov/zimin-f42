import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P09

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked36 : checkWindow anchor 9216 256 (c36 ++ [false, false, true, true, false, false, true, true, false, false, false, true, false, true, true, true, true, true, false, false, true, true, false, false, true]) = true := by decide +kernel

theorem checked37 : checkWindow anchor 9472 256 (c37 ++ [true, true, false, false, true, true, false, false, true, true, true, true, false, true, false, true, false, false, false, true, true, false, false, true, true]) = true := by decide +kernel

theorem checked38 : checkWindow anchor 9728 256 (c38 ++ [false, false, true, false, false, true, false, false, false, false, false, true, true, false, true, true, false, true, false, false, true, false, false, true, true]) = true := by decide +kernel

theorem checked39 : checkWindow anchor 9984 256 (c39 ++ [false, false, true, false, false, true, false, true, true, false, true, true, false, false, false, false, true, false, false, true, false, false, true, true, true]) = true := by decide +kernel

end Zimin.F42.Lower
