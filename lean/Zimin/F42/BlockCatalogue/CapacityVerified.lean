import Zimin.F42.BlockCatalogue.CapacityBatch00
import Zimin.F42.BlockCatalogue.CapacityBatch01
import Zimin.F42.BlockCatalogue.CapacityBatch02
import Zimin.F42.BlockCatalogue.CapacityBatch03
import Zimin.F42.BlockCatalogue.CapacityBatch04
import Zimin.F42.BlockCatalogue.CapacityBatch05
import Zimin.F42.BlockCatalogue.CapacityBatch06
import Zimin.F42.BlockCatalogue.CapacityBatch07

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.CapacityCert
open Words Zimin.F42.LabelDictionary

/-- The dictionary splits at its 34 occupied depth-six prefixes. -/
theorem all_checked : treeCheck [] Dict.dict = true :=
  (treeCheck_node (p := []) (treeCheck_node (p := [false]) (treeCheck_node (p := [false, false]) (treeCheck_node (p := [false, false, false]) (treeCheck_node (p := [false, false, false, false]) (treeCheck_node (p := [false, false, false, false, false]) part_000000 (by rfl)) (by rfl)) (treeCheck_node (p := [false, false, false, true]) (treeCheck_node (p := [false, false, false, true, false]) part_000100 part_000101) (treeCheck_node (p := [false, false, false, true, true]) part_000110 part_000111))) (by rfl)) (treeCheck_node (p := [false, true]) (treeCheck_node (p := [false, true, false]) (treeCheck_node (p := [false, true, false, false]) (treeCheck_node (p := [false, true, false, false, false]) part_010000 part_010001) (treeCheck_node (p := [false, true, false, false, true]) part_010010 part_010011)) (treeCheck_node (p := [false, true, false, true]) (treeCheck_node (p := [false, true, false, true, false]) part_010100 part_010101) (treeCheck_node (p := [false, true, false, true, true]) part_010110 part_010111))) (treeCheck_node (p := [false, true, true]) (treeCheck_node (p := [false, true, true, false]) (treeCheck_node (p := [false, true, true, false, false]) part_011000 part_011001) (treeCheck_node (p := [false, true, true, false, true]) part_011010 part_011011)) (by rfl)))) (treeCheck_node (p := [true]) (treeCheck_node (p := [true, false]) (treeCheck_node (p := [true, false, false]) (by rfl) (treeCheck_node (p := [true, false, false, true]) (treeCheck_node (p := [true, false, false, true, false]) part_100100 part_100101) (treeCheck_node (p := [true, false, false, true, true]) part_100110 part_100111))) (treeCheck_node (p := [true, false, true]) (treeCheck_node (p := [true, false, true, false]) (treeCheck_node (p := [true, false, true, false, false]) part_101000 part_101001) (treeCheck_node (p := [true, false, true, false, true]) part_101010 part_101011)) (treeCheck_node (p := [true, false, true, true]) (treeCheck_node (p := [true, false, true, true, false]) part_101100 part_101101) (treeCheck_node (p := [true, false, true, true, true]) part_101110 part_101111)))) (treeCheck_node (p := [true, true]) (by rfl) (treeCheck_node (p := [true, true, true]) (treeCheck_node (p := [true, true, true, false]) (treeCheck_node (p := [true, true, true, false, false]) part_111000 part_111001) (treeCheck_node (p := [true, true, true, false, true]) part_111010 part_111011)) (treeCheck_node (p := [true, true, true, true]) (by rfl) (treeCheck_node (p := [true, true, true, true, true]) (by rfl) part_111111))))))

end Zimin.F42.BlockCatalogue.CapacityCert
