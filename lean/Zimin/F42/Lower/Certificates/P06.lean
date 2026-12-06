import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P06

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked24 : checkWindow anchor 6144 256 (c24 ++ [true, false, true, true, false, true, true, true, true, true, false, false, false, false, false, false, true, false, true, true, false, true, true, true, true]) = true := by decide +kernel

theorem checked25 : checkWindow anchor 6400 256 (c25 ++ [true, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false, false, false, true, false, false, true, true, true, true]) = true := by decide +kernel

theorem checked26 : checkWindow anchor 6656 256 (c26 ++ [false, false, true, false, false, true, true, false, true, true, true, false, false, false, false, true, false, false, true, false, true, true, true, false, false]) = true := by decide +kernel

theorem checked27 : checkWindow anchor 6912 256 (c27 ++ [false, false, true, false, true, false, true, true, true, true, true, false, false, false, true, true, false, false, true, true, false, true, true, true, false]) = true := by decide +kernel

end Zimin.F42.Lower
