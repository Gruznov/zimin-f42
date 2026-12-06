import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_23401`: parents 23401 … 23528

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 23401 23529` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_23401
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨31230, by decide⟩, .live ⟨31231, by decide⟩),
  (.live ⟨31232, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨31233, by decide⟩, .live ⟨31234, by decide⟩),
  (.live ⟨31235, by decide⟩, .live ⟨31236, by decide⟩),
  (.live ⟨31237, by decide⟩, .live ⟨31238, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨31239, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨31240, by decide⟩, .live ⟨31241, by decide⟩),
  (.live ⟨31242, by decide⟩, .live ⟨31243, by decide⟩),
  (.live ⟨31244, by decide⟩, .live ⟨31245, by decide⟩),
  (.live ⟨31246, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨31247, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨31248, by decide⟩, .live ⟨31249, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨31250, by decide⟩),
  (.live ⟨31251, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨31252, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨31253, by decide⟩),
  (.live ⟨31254, by decide⟩, .live ⟨31255, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨31256, by decide⟩),
  (.live ⟨31257, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨31258, by decide⟩, .live ⟨31259, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨31260, by decide⟩),
  (.live ⟨31261, by decide⟩, .live ⟨31262, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨31263, by decide⟩),
  (.live ⟨31264, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨31265, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨31266, by decide⟩, .live ⟨31267, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨31268, by decide⟩),
  (.live ⟨31269, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨31270, by decide⟩),
  (.live ⟨31271, by decide⟩, .live ⟨31272, by decide⟩),
  (.live ⟨31273, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨31274, by decide⟩),
  (.live ⟨31275, by decide⟩, .live ⟨31276, by decide⟩),
  (.live ⟨31277, by decide⟩, .live ⟨31278, by decide⟩),
  (.live ⟨31279, by decide⟩, .live ⟨31280, by decide⟩),
  (.live ⟨31281, by decide⟩, .live ⟨31282, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨31283, by decide⟩),
  (.live ⟨31284, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨31285, by decide⟩, .live ⟨31286, by decide⟩),
  (.live ⟨31287, by decide⟩, .live ⟨31288, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨31289, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨31290, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨31291, by decide⟩),
  (.live ⟨31292, by decide⟩, .live ⟨31293, by decide⟩),
  (.live ⟨31294, by decide⟩, .live ⟨31295, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨31296, by decide⟩),
  (.live ⟨31297, by decide⟩, .live ⟨31298, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,false], .live ⟨31299, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨31300, by decide⟩),
  (.live ⟨31301, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨31302, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨31303, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,true,false], .live ⟨31304, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,false,true,false], .live ⟨31305, by decide⟩),
  (.live ⟨31306, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨31307, by decide⟩, .live ⟨31308, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨31309, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨31310, by decide⟩),
  (.live ⟨31311, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨31312, by decide⟩, .live ⟨31313, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨31314, by decide⟩),
  (.live ⟨31315, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨31316, by decide⟩),
  (.live ⟨31317, by decide⟩, .live ⟨31318, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false], .live ⟨31319, by decide⟩),
  (.live ⟨31320, by decide⟩, .live ⟨31321, by decide⟩),
  (.live ⟨31322, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨31323, by decide⟩, .live ⟨31324, by decide⟩),
  (.live ⟨31325, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨31326, by decide⟩, .live ⟨31327, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨31328, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨31329, by decide⟩),
  (.live ⟨31330, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨31331, by decide⟩),
  (.live ⟨31332, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨31333, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨31334, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨31335, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true,false], .live ⟨31336, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,false,true,false], .live ⟨31337, by decide⟩),
  (.live ⟨31338, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨31339, by decide⟩, .live ⟨31340, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .live ⟨31341, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨31342, by decide⟩),
  (.live ⟨31343, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨31344, by decide⟩, .live ⟨31345, by decide⟩),
  (.live ⟨31346, by decide⟩, .live ⟨31347, by decide⟩),
  (.live ⟨31348, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨31349, by decide⟩, .live ⟨31350, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true,false], .live ⟨31351, by decide⟩),
  (.live ⟨31352, by decide⟩, .live ⟨31353, by decide⟩),
  (.live ⟨31354, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨31355, by decide⟩, .live ⟨31356, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,false,false,false], .live ⟨31357, by decide⟩),
  (.live ⟨31358, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨31359, by decide⟩, .live ⟨31360, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false], .live ⟨31361, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .live ⟨31362, by decide⟩),
  (.live ⟨31363, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨31364, by decide⟩, .live ⟨31365, by decide⟩),
  (.live ⟨31366, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨31367, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨31368, by decide⟩),
  (.live ⟨31369, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨31370, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨31371, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨31372, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false], .live ⟨31373, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,true,true,false,false,true,false], .live ⟨31374, by decide⟩),
  (.live ⟨31375, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨31376, by decide⟩, .live ⟨31377, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .live ⟨31378, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨31379, by decide⟩),
  (.live ⟨31380, by decide⟩, .live ⟨31381, by decide⟩),
  (.live ⟨31382, by decide⟩, .live ⟨31383, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨31384, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 23401) (.missing, .missing)
def part0 : List ℕ := [23401, 23402, 23403, 23404, 23405, 23406, 23407, 23408, 23409, 23410, 23411, 23412, 23413, 23414, 23415, 23416]
def part1 : List ℕ := [23417, 23418, 23419, 23420, 23421, 23422, 23423, 23424, 23425, 23426, 23427, 23428, 23429, 23430, 23431, 23432]
def part2 : List ℕ := [23433, 23434, 23435, 23436, 23437, 23438, 23439, 23440, 23441, 23442, 23443, 23444, 23445, 23446, 23447, 23448]
def part3 : List ℕ := [23449, 23450, 23451, 23452, 23453, 23454, 23455, 23456, 23457, 23458, 23459, 23460, 23461, 23462, 23463, 23464]
def part4 : List ℕ := [23465, 23466, 23467, 23468, 23469, 23470, 23471, 23472, 23473, 23474, 23475, 23476, 23477, 23478, 23479, 23480]
def part5 : List ℕ := [23481, 23482, 23483, 23484, 23485, 23486, 23487, 23488, 23489, 23490, 23491, 23492, 23493, 23494, 23495, 23496]
def part6 : List ℕ := [23497, 23498, 23499, 23500, 23501, 23502, 23503, 23504, 23505, 23506, 23507, 23508, 23509, 23510, 23511, 23512]
def part7 : List ℕ := [23513, 23514, 23515, 23516, 23517, 23518, 23519, 23520, 23521, 23522, 23523, 23524, 23525, 23526, 23527, 23528]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 23401 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 23401 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 23401 23529 := isem_of_all desc 37411 23401 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_23401
