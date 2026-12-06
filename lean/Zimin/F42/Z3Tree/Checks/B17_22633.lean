import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_22633`: parents 22633 … 22760

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 22633 22761` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_22633
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨30300, by decide⟩, .live ⟨30301, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨30302, by decide⟩),
  (.live ⟨30303, by decide⟩, .live ⟨30304, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨30305, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨30306, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨30307, by decide⟩),
  (.live ⟨30308, by decide⟩, .live ⟨30309, by decide⟩),
  (.live ⟨30310, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨30311, by decide⟩, .live ⟨30312, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨30313, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨30314, by decide⟩, .live ⟨30315, by decide⟩),
  (.live ⟨30316, by decide⟩, .live ⟨30317, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨30318, by decide⟩),
  (.live ⟨30319, by decide⟩, .live ⟨30320, by decide⟩),
  (.live ⟨30321, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨30322, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨30323, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨30324, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨30325, by decide⟩, .live ⟨30326, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨30327, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨30328, by decide⟩, .live ⟨30329, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨30330, by decide⟩),
  (.live ⟨30331, by decide⟩, .live ⟨30332, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨30333, by decide⟩, .live ⟨30334, by decide⟩),
  (.live ⟨30335, by decide⟩, .live ⟨30336, by decide⟩),
  (.live ⟨30337, by decide⟩, .live ⟨30338, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,true,false], .live ⟨30339, by decide⟩),
  (.live ⟨30340, by decide⟩, .live ⟨30341, by decide⟩),
  (.live ⟨30342, by decide⟩, .live ⟨30343, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨30344, by decide⟩),
  (.live ⟨30345, by decide⟩, .live ⟨30346, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨30347, by decide⟩, .live ⟨30348, by decide⟩),
  (.live ⟨30349, by decide⟩, .live ⟨30350, by decide⟩),
  (.live ⟨30351, by decide⟩, .live ⟨30352, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true]⟩ [false,true,true,false,false,false,true,false,true,false,true,true,false], .live ⟨30353, by decide⟩),
  (.live ⟨30354, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨30355, by decide⟩, .live ⟨30356, by decide⟩),
  (.live ⟨30357, by decide⟩, .live ⟨30358, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨30359, by decide⟩, .live ⟨30360, by decide⟩),
  (.live ⟨30361, by decide⟩, .live ⟨30362, by decide⟩),
  (.live ⟨30363, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨30364, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨30365, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .live ⟨30366, by decide⟩),
  (.live ⟨30367, by decide⟩, .live ⟨30368, by decide⟩),
  (.live ⟨30369, by decide⟩, .live ⟨30370, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨30371, by decide⟩),
  (.live ⟨30372, by decide⟩, .live ⟨30373, by decide⟩),
  (.live ⟨30374, by decide⟩, .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨30375, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨30376, by decide⟩, .live ⟨30377, by decide⟩),
  (.live ⟨30378, by decide⟩, .live ⟨30379, by decide⟩),
  (.live ⟨30380, by decide⟩, .live ⟨30381, by decide⟩),
  (.live ⟨30382, by decide⟩, .cut ⟨[true], [false,false], [true,true,false]⟩ [true,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨30383, by decide⟩, .live ⟨30384, by decide⟩),
  (.live ⟨30385, by decide⟩, .live ⟨30386, by decide⟩),
  (.live ⟨30387, by decide⟩, .live ⟨30388, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨30389, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨30390, by decide⟩, .live ⟨30391, by decide⟩),
  (.live ⟨30392, by decide⟩, .live ⟨30393, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨30394, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .live ⟨30395, by decide⟩),
  (.live ⟨30396, by decide⟩, .live ⟨30397, by decide⟩),
  (.live ⟨30398, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨30399, by decide⟩, .live ⟨30400, by decide⟩),
  (.live ⟨30401, by decide⟩, .live ⟨30402, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨30403, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,false], .live ⟨30404, by decide⟩),
  (.live ⟨30405, by decide⟩, .live ⟨30406, by decide⟩),
  (.live ⟨30407, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨30408, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨30409, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨30410, by decide⟩, .live ⟨30411, by decide⟩),
  (.live ⟨30412, by decide⟩, .live ⟨30413, by decide⟩),
  (.live ⟨30414, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨30415, by decide⟩, .live ⟨30416, by decide⟩),
  (.live ⟨30417, by decide⟩, .live ⟨30418, by decide⟩),
  (.live ⟨30419, by decide⟩, .live ⟨30420, by decide⟩),
  (.live ⟨30421, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨30422, by decide⟩, .live ⟨30423, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨30424, by decide⟩, .live ⟨30425, by decide⟩),
  (.live ⟨30426, by decide⟩, .live ⟨30427, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨30428, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨30429, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨30430, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨30431, by decide⟩, .live ⟨30432, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨30433, by decide⟩),
  (.live ⟨30434, by decide⟩, .live ⟨30435, by decide⟩),
  (.live ⟨30436, by decide⟩, .live ⟨30437, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨30438, by decide⟩, .live ⟨30439, by decide⟩),
  (.live ⟨30440, by decide⟩, .live ⟨30441, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨30442, by decide⟩, .live ⟨30443, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨30444, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨30445, by decide⟩, .live ⟨30446, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨30447, by decide⟩),
  (.live ⟨30448, by decide⟩, .live ⟨30449, by decide⟩),
  (.live ⟨30450, by decide⟩, .live ⟨30451, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨30452, by decide⟩, .live ⟨30453, by decide⟩),
  (.live ⟨30454, by decide⟩, .live ⟨30455, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨30456, by decide⟩),
  (.live ⟨30457, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨30458, by decide⟩, .live ⟨30459, by decide⟩),
  (.live ⟨30460, by decide⟩, .live ⟨30461, by decide⟩),
  (.live ⟨30462, by decide⟩, .live ⟨30463, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 22633) (.missing, .missing)
def part0 : List ℕ := [22633, 22634, 22635, 22636, 22637, 22638, 22639, 22640, 22641, 22642, 22643, 22644, 22645, 22646, 22647, 22648]
def part1 : List ℕ := [22649, 22650, 22651, 22652, 22653, 22654, 22655, 22656, 22657, 22658, 22659, 22660, 22661, 22662, 22663, 22664]
def part2 : List ℕ := [22665, 22666, 22667, 22668, 22669, 22670, 22671, 22672, 22673, 22674, 22675, 22676, 22677, 22678, 22679, 22680]
def part3 : List ℕ := [22681, 22682, 22683, 22684, 22685, 22686, 22687, 22688, 22689, 22690, 22691, 22692, 22693, 22694, 22695, 22696]
def part4 : List ℕ := [22697, 22698, 22699, 22700, 22701, 22702, 22703, 22704, 22705, 22706, 22707, 22708, 22709, 22710, 22711, 22712]
def part5 : List ℕ := [22713, 22714, 22715, 22716, 22717, 22718, 22719, 22720, 22721, 22722, 22723, 22724, 22725, 22726, 22727, 22728]
def part6 : List ℕ := [22729, 22730, 22731, 22732, 22733, 22734, 22735, 22736, 22737, 22738, 22739, 22740, 22741, 22742, 22743, 22744]
def part7 : List ℕ := [22745, 22746, 22747, 22748, 22749, 22750, 22751, 22752, 22753, 22754, 22755, 22756, 22757, 22758, 22759, 22760]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 22633 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 22633 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 22633 22761 := isem_of_all desc 37411 22633 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_22633
