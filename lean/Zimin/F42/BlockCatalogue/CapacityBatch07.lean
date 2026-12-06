import Zimin.F42.BlockCatalogue.CapacityData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.LabelDictionary

theorem part_010100 : treeCheck [false, true, false, true, false, false] Dict.d010100 = true := by decide +kernel

theorem part_101101 : treeCheck [true, false, true, true, false, true] Dict.d101101 = true := by decide +kernel

theorem part_101111 : treeCheck [true, false, true, true, true, true] Dict.d101111 = true := by decide +kernel

theorem part_111000 : treeCheck [true, true, true, false, false, false] Dict.d111000 = true := by decide +kernel

theorem part_111011 : treeCheck [true, true, true, false, true, true] Dict.d111011 = true := by decide +kernel

theorem part_111111 : treeCheck [true, true, true, true, true, true] Dict.d111111 = true := by decide +kernel

end Zimin.F42.BlockCatalogue.CapacityCert
