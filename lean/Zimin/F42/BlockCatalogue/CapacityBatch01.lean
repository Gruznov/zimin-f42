import Zimin.F42.BlockCatalogue.CapacityData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.LabelDictionary

theorem part_100111 : treeCheck [true, false, false, true, true, true] Dict.d100111 = true := by decide +kernel

theorem part_101001 : treeCheck [true, false, true, false, false, true] Dict.d101001 = true := by decide +kernel

theorem part_111010 : treeCheck [true, true, true, false, true, false] Dict.d111010 = true := by decide +kernel

end Zimin.F42.BlockCatalogue.CapacityCert
