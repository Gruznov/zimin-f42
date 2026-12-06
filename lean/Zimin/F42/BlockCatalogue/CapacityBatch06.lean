import Zimin.F42.BlockCatalogue.CapacityData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.LabelDictionary

theorem part_000000 : treeCheck [false, false, false, false, false, false] Dict.d000000 = true := by decide +kernel

theorem part_000100 : treeCheck [false, false, false, true, false, false] Dict.d000100 = true := by decide +kernel

theorem part_000111 : treeCheck [false, false, false, true, true, true] Dict.d000111 = true := by decide +kernel

theorem part_010000 : treeCheck [false, true, false, false, false, false] Dict.d010000 = true := by decide +kernel

theorem part_010010 : treeCheck [false, true, false, false, true, false] Dict.d010010 = true := by decide +kernel

theorem part_101011 : treeCheck [true, false, true, false, true, true] Dict.d101011 = true := by decide +kernel

end Zimin.F42.BlockCatalogue.CapacityCert
