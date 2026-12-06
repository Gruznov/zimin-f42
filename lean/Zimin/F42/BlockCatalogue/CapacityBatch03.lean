import Zimin.F42.BlockCatalogue.CapacityData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.LabelDictionary

theorem part_011010 : treeCheck [false, true, true, false, true, false] Dict.d011010 = true := by decide +kernel

theorem part_100100 : treeCheck [true, false, false, true, false, false] Dict.d100100 = true := by decide +kernel

theorem part_100110 : treeCheck [true, false, false, true, true, false] Dict.d100110 = true := by decide +kernel

theorem part_101110 : treeCheck [true, false, true, true, true, false] Dict.d101110 = true := by decide +kernel

end Zimin.F42.BlockCatalogue.CapacityCert
