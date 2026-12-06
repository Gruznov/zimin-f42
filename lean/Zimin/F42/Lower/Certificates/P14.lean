import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P14

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked56 : checkWindow anchor 14336 256 (c56 ++ [true, true, false, true, true, false, true, true, true, false, false, true, false, false, false, true, true, false, true, true, false, true, true, true, false]) = true := by decide +kernel

theorem checked57 : checkWindow anchor 14592 256 (c57 ++ [false, false, false, true, true, false, true, true, false, true, true, true, true, true, true, false, false, false, false, false, true, true, false, true, true]) = true := by decide +kernel

theorem checked58 : checkWindow anchor 14848 256 (c58 ++ [false, true, false, false, false, true, true, true, true, true, false, false, true, false, false, false, false, false, true, true, false, true, true, false, true]) = true := by decide +kernel

theorem checked59 : checkWindow anchor 15104 256 (c59 ++ [true, true, false, true, true, false, false, false, false, true, true, true, false, true, true, false, true, true, false, false, false, false, true, true, true]) = true := by decide +kernel

end Zimin.F42.Lower
