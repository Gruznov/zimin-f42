import Zimin.F42.BlockCatalogue.CapacityData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.LabelDictionary

theorem part_000110 : treeCheck [false, false, false, true, true, false] Dict.d000110 = true := by decide +kernel

theorem part_010011 : treeCheck [false, true, false, false, true, true] Dict.d010011 = true := by decide +kernel

theorem part_010101 : treeCheck [false, true, false, true, false, true] Dict.d010101 = true := by decide +kernel

theorem part_010111 : treeCheck [false, true, false, true, true, true] Dict.d010111 = true := by decide +kernel

end Zimin.F42.BlockCatalogue.CapacityCert
