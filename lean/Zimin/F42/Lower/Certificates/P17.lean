import Zimin.F42.Lower.WitnessCheck
import Zimin.F42.Lower.Anchors
import Zimin.F42.Lower.Pages.P17

set_option maxRecDepth 100000

namespace Zimin.F42.Lower
open Zimin.Words

theorem checked68 : checkWindow anchor 17408 256 (c68 ++ [true, true, true, false, false, false, false, true, false, false, true, true, false, false, true, true, false, true, true, true, true, true, false, false, false]) = true := by decide +kernel

theorem checked69 : checkWindow anchor 17664 256 (c69 ++ [true, false, false, true, true, false, false, true, true, true, true, true, false, false, false, false, true, false, true, true, false, false, true, true, true]) = true := by decide +kernel

theorem checked70 : checkWindow anchor 17920 256 (c70 ++ [true, false, false, false, false, false, true, true, false, false, true, true, false, true, false, true, true, true, true, false, false, false, false, false, true]) = true := by decide +kernel

theorem checked71 : checkWindow anchor 18176 256 (c71 ++ [true, false, false, true, false, true, true, false, true, true, false, false, true, true, true, true, true, false, false, false, false, true, false, false, true]) = true := by decide +kernel

end Zimin.F42.Lower
