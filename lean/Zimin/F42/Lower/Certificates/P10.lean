import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P10

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked40 : checkWindow anchor 10240 256 (c40 ++ [true, false, false, false, false, false, true, true, false, false, true, true, false, false, true, false, true, false, true, true, true, true, false, true, true]) = true := by decide +kernel

theorem checked41 : checkWindow anchor 10496 256 (c41 ++ [false, false, true, true, false, false, true, true, true, true, true, true, false, true, false, true, false, false, false, false, true, true, false, false, true]) = true := by decide +kernel

theorem checked42 : checkWindow anchor 10752 256 (c42 ++ [false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, false, true, true, true, true, false, false, true, true, false]) = true := by decide +kernel

theorem checked43 : checkWindow anchor 11008 256 (c43 ++ [true, false, true, false, true, true, false, false, true, true, false, false, true, true, true, false, true, false, true, false, false, false, false, true, true]) = true := by decide +kernel

end Zimin.F42.Lower
