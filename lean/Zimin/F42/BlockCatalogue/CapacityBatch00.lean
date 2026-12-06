import Zimin.F42.BlockCatalogue.CapacityData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.LabelDictionary

theorem part_000101 : treeCheck [false, false, false, true, false, true] Dict.d000101 = true := by decide +kernel

theorem part_011000 : treeCheck [false, true, true, false, false, false] Dict.d011000 = true := by decide +kernel

theorem part_100101 : treeCheck [true, false, false, true, false, true] Dict.d100101 = true := by decide +kernel

end Zimin.F42.BlockCatalogue.CapacityCert
