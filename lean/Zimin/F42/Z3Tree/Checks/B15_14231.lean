import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_14231`: parents 14231 … 14358

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 14231 14359` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_14231
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .live ⟨20240, by decide⟩),
  (.live ⟨20241, by decide⟩, .live ⟨20242, by decide⟩),
  (.live ⟨20243, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨20244, by decide⟩, .live ⟨20245, by decide⟩),
  (.live ⟨20246, by decide⟩, .live ⟨20247, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨20248, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,false], .live ⟨20249, by decide⟩),
  (.live ⟨20250, by decide⟩, .live ⟨20251, by decide⟩),
  (.live ⟨20252, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨20253, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨20254, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨20255, by decide⟩),
  (.live ⟨20256, by decide⟩, .live ⟨20257, by decide⟩),
  (.live ⟨20258, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨20259, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨20260, by decide⟩, .live ⟨20261, by decide⟩),
  (.live ⟨20262, by decide⟩, .live ⟨20263, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨20264, by decide⟩),
  (.live ⟨20265, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨20266, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨20267, by decide⟩, .live ⟨20268, by decide⟩),
  (.live ⟨20269, by decide⟩, .live ⟨20270, by decide⟩),
  (.live ⟨20271, by decide⟩, .live ⟨20272, by decide⟩),
  (.live ⟨20273, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨20274, by decide⟩, .live ⟨20275, by decide⟩),
  (.live ⟨20276, by decide⟩, .live ⟨20277, by decide⟩),
  (.live ⟨20278, by decide⟩, .live ⟨20279, by decide⟩),
  (.live ⟨20280, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨20281, by decide⟩, .live ⟨20282, by decide⟩),
  (.live ⟨20283, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨20284, by decide⟩, .live ⟨20285, by decide⟩),
  (.live ⟨20286, by decide⟩, .live ⟨20287, by decide⟩),
  (.live ⟨20288, by decide⟩, .live ⟨20289, by decide⟩),
  (.live ⟨20290, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨20291, by decide⟩, .live ⟨20292, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨20293, by decide⟩),
  (.live ⟨20294, by decide⟩, .live ⟨20295, by decide⟩),
  (.live ⟨20296, by decide⟩, .live ⟨20297, by decide⟩),
  (.live ⟨20298, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨20299, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨20300, by decide⟩),
  (.live ⟨20301, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨20302, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨20303, by decide⟩, .live ⟨20304, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨20305, by decide⟩),
  (.live ⟨20306, by decide⟩, .live ⟨20307, by decide⟩),
  (.live ⟨20308, by decide⟩, .live ⟨20309, by decide⟩),
  (.live ⟨20310, by decide⟩, .live ⟨20311, by decide⟩),
  (.live ⟨20312, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨20313, by decide⟩, .live ⟨20314, by decide⟩),
  (.live ⟨20315, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨20316, by decide⟩, .live ⟨20317, by decide⟩),
  (.live ⟨20318, by decide⟩, .live ⟨20319, by decide⟩),
  (.live ⟨20320, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨20321, by decide⟩, .live ⟨20322, by decide⟩),
  (.live ⟨20323, by decide⟩, .live ⟨20324, by decide⟩),
  (.live ⟨20325, by decide⟩, .live ⟨20326, by decide⟩),
  (.live ⟨20327, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.live ⟨20328, by decide⟩, .live ⟨20329, by decide⟩),
  (.live ⟨20330, by decide⟩, .live ⟨20331, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨20332, by decide⟩),
  (.live ⟨20333, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨20334, by decide⟩, .live ⟨20335, by decide⟩),
  (.live ⟨20336, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,false,true,true,false,false,true]),
  (.live ⟨20337, by decide⟩, .live ⟨20338, by decide⟩),
  (.live ⟨20339, by decide⟩, .live ⟨20340, by decide⟩),
  (.live ⟨20341, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨20342, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨20343, by decide⟩),
  (.live ⟨20344, by decide⟩, .live ⟨20345, by decide⟩),
  (.live ⟨20346, by decide⟩, .live ⟨20347, by decide⟩),
  (.live ⟨20348, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨20349, by decide⟩, .live ⟨20350, by decide⟩),
  (.live ⟨20351, by decide⟩, .live ⟨20352, by decide⟩),
  (.live ⟨20353, by decide⟩, .live ⟨20354, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨20355, by decide⟩),
  (.live ⟨20356, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨20357, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨20358, by decide⟩, .live ⟨20359, by decide⟩),
  (.live ⟨20360, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨20361, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨20362, by decide⟩, .live ⟨20363, by decide⟩),
  (.live ⟨20364, by decide⟩, .live ⟨20365, by decide⟩),
  (.live ⟨20366, by decide⟩, .live ⟨20367, by decide⟩),
  (.live ⟨20368, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨20369, by decide⟩, .live ⟨20370, by decide⟩),
  (.live ⟨20371, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨20372, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨20373, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,false,true]),
  (.live ⟨20374, by decide⟩, .live ⟨20375, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨20376, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨20377, by decide⟩),
  (.live ⟨20378, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨20379, by decide⟩, .live ⟨20380, by decide⟩),
  (.live ⟨20381, by decide⟩, .live ⟨20382, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨20383, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨20384, by decide⟩),
  (.live ⟨20385, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨20386, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨20387, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨20388, by decide⟩, .live ⟨20389, by decide⟩),
  (.live ⟨20390, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨20391, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨20392, by decide⟩),
  (.live ⟨20393, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨20394, by decide⟩),
  (.live ⟨20395, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨20396, by decide⟩, .live ⟨20397, by decide⟩),
  (.live ⟨20398, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨20399, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨20400, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨20401, by decide⟩),
  (.live ⟨20402, by decide⟩, .live ⟨20403, by decide⟩),
  (.live ⟨20404, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨20405, by decide⟩, .live ⟨20406, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨20407, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨20408, by decide⟩, .live ⟨20409, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 14231) (.missing, .missing)
def part0 : List ℕ := [14231, 14232, 14233, 14234, 14235, 14236, 14237, 14238, 14239, 14240, 14241, 14242, 14243, 14244, 14245, 14246]
def part1 : List ℕ := [14247, 14248, 14249, 14250, 14251, 14252, 14253, 14254, 14255, 14256, 14257, 14258, 14259, 14260, 14261, 14262]
def part2 : List ℕ := [14263, 14264, 14265, 14266, 14267, 14268, 14269, 14270, 14271, 14272, 14273, 14274, 14275, 14276, 14277, 14278]
def part3 : List ℕ := [14279, 14280, 14281, 14282, 14283, 14284, 14285, 14286, 14287, 14288, 14289, 14290, 14291, 14292, 14293, 14294]
def part4 : List ℕ := [14295, 14296, 14297, 14298, 14299, 14300, 14301, 14302, 14303, 14304, 14305, 14306, 14307, 14308, 14309, 14310]
def part5 : List ℕ := [14311, 14312, 14313, 14314, 14315, 14316, 14317, 14318, 14319, 14320, 14321, 14322, 14323, 14324, 14325, 14326]
def part6 : List ℕ := [14327, 14328, 14329, 14330, 14331, 14332, 14333, 14334, 14335, 14336, 14337, 14338, 14339, 14340, 14341, 14342]
def part7 : List ℕ := [14343, 14344, 14345, 14346, 14347, 14348, 14349, 14350, 14351, 14352, 14353, 14354, 14355, 14356, 14357, 14358]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 14231 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 14231 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 14231 14359 := isem_of_all desc 21353 14231 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_14231
