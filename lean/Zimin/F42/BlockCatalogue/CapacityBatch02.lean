import Zimin.F42.BlockCatalogue.CapacityData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.LabelDictionary

theorem part_010001 : treeCheck [false, true, false, false, false, true] Dict.d010001 = true := by decide +kernel

theorem part_010110 : treeCheck [false, true, false, true, true, false] Dict.d010110 = true := by decide +kernel

theorem part_011001 : treeCheck [false, true, true, false, false, true] Dict.d011001 = true := by decide +kernel

theorem part_011011 : treeCheck [false, true, true, false, true, true] Dict.d011011 = true := by decide +kernel

end Zimin.F42.BlockCatalogue.CapacityCert
