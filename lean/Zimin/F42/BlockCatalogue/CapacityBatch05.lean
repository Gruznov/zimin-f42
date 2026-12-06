import Zimin.F42.BlockCatalogue.CapacityData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.LabelDictionary

theorem part_101000 : treeCheck [true, false, true, false, false, false] Dict.d101000 = true := by decide +kernel

theorem part_101010 : treeCheck [true, false, true, false, true, false] Dict.d101010 = true := by decide +kernel

theorem part_101100 : treeCheck [true, false, true, true, false, false] Dict.d101100 = true := by decide +kernel

theorem part_111001 : treeCheck [true, true, true, false, false, true] Dict.d111001 = true := by decide +kernel

end Zimin.F42.BlockCatalogue.CapacityCert
