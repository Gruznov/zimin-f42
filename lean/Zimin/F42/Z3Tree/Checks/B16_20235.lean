import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_20235`: parents 20235 … 20362

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 20235 20363` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_20235
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨27584, by decide⟩, .live ⟨27585, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨27586, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨27587, by decide⟩, .live ⟨27588, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨27589, by decide⟩),
  (.live ⟨27590, by decide⟩, .live ⟨27591, by decide⟩),
  (.live ⟨27592, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨27593, by decide⟩, .live ⟨27594, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨27595, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨27596, by decide⟩, .live ⟨27597, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨27598, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨27599, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,true,true,false], .live ⟨27600, by decide⟩),
  (.live ⟨27601, by decide⟩, .live ⟨27602, by decide⟩),
  (.live ⟨27603, by decide⟩, .live ⟨27604, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨27605, by decide⟩),
  (.live ⟨27606, by decide⟩, .live ⟨27607, by decide⟩),
  (.live ⟨27608, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨27609, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨27610, by decide⟩, .live ⟨27611, by decide⟩),
  (.live ⟨27612, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨27613, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨27614, by decide⟩, .live ⟨27615, by decide⟩),
  (.live ⟨27616, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨27617, by decide⟩, .live ⟨27618, by decide⟩),
  (.live ⟨27619, by decide⟩, .live ⟨27620, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨27621, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .live ⟨27622, by decide⟩),
  (.live ⟨27623, by decide⟩, .live ⟨27624, by decide⟩),
  (.live ⟨27625, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨27626, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨27627, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨27628, by decide⟩),
  (.live ⟨27629, by decide⟩, .live ⟨27630, by decide⟩),
  (.live ⟨27631, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨27632, by decide⟩, .live ⟨27633, by decide⟩),
  (.live ⟨27634, by decide⟩, .live ⟨27635, by decide⟩),
  (.live ⟨27636, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨27637, by decide⟩, .live ⟨27638, by decide⟩),
  (.live ⟨27639, by decide⟩, .live ⟨27640, by decide⟩),
  (.live ⟨27641, by decide⟩, .live ⟨27642, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨27643, by decide⟩, .live ⟨27644, by decide⟩),
  (.live ⟨27645, by decide⟩, .live ⟨27646, by decide⟩),
  (.live ⟨27647, by decide⟩, .live ⟨27648, by decide⟩),
  (.live ⟨27649, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨27650, by decide⟩, .live ⟨27651, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨27652, by decide⟩),
  (.live ⟨27653, by decide⟩, .live ⟨27654, by decide⟩),
  (.live ⟨27655, by decide⟩, .live ⟨27656, by decide⟩),
  (.live ⟨27657, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨27658, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨27659, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,true,false]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,true,false,false,true]),
  (.live ⟨27660, by decide⟩, .live ⟨27661, by decide⟩),
  (.live ⟨27662, by decide⟩, .live ⟨27663, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨27664, by decide⟩),
  (.live ⟨27665, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨27666, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨27667, by decide⟩, .live ⟨27668, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨27669, by decide⟩),
  (.live ⟨27670, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨27671, by decide⟩, .live ⟨27672, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨27673, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨27674, by decide⟩),
  (.live ⟨27675, by decide⟩, .live ⟨27676, by decide⟩),
  (.live ⟨27677, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,true,false,false,false]⟩ [true,false,false,true,true,true,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨27678, by decide⟩, .live ⟨27679, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨27680, by decide⟩),
  (.live ⟨27681, by decide⟩, .live ⟨27682, by decide⟩),
  (.live ⟨27683, by decide⟩, .live ⟨27684, by decide⟩),
  (.live ⟨27685, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨27686, by decide⟩, .live ⟨27687, by decide⟩),
  (.live ⟨27688, by decide⟩, .live ⟨27689, by decide⟩),
  (.live ⟨27690, by decide⟩, .live ⟨27691, by decide⟩),
  (.live ⟨27692, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨27693, by decide⟩, .live ⟨27694, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨27695, by decide⟩),
  (.live ⟨27696, by decide⟩, .live ⟨27697, by decide⟩),
  (.live ⟨27698, by decide⟩, .live ⟨27699, by decide⟩),
  (.live ⟨27700, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨27701, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨27702, by decide⟩),
  (.live ⟨27703, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨27704, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨27705, by decide⟩, .live ⟨27706, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨27707, by decide⟩),
  (.live ⟨27708, by decide⟩, .live ⟨27709, by decide⟩),
  (.live ⟨27710, by decide⟩, .live ⟨27711, by decide⟩),
  (.live ⟨27712, by decide⟩, .live ⟨27713, by decide⟩),
  (.live ⟨27714, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨27715, by decide⟩, .live ⟨27716, by decide⟩),
  (.live ⟨27717, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨27718, by decide⟩, .live ⟨27719, by decide⟩),
  (.live ⟨27720, by decide⟩, .live ⟨27721, by decide⟩),
  (.live ⟨27722, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨27723, by decide⟩, .live ⟨27724, by decide⟩),
  (.live ⟨27725, by decide⟩, .live ⟨27726, by decide⟩),
  (.live ⟨27727, by decide⟩, .live ⟨27728, by decide⟩),
  (.live ⟨27729, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.live ⟨27730, by decide⟩, .live ⟨27731, by decide⟩),
  (.live ⟨27732, by decide⟩, .live ⟨27733, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨27734, by decide⟩),
  (.live ⟨27735, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨27736, by decide⟩, .live ⟨27737, by decide⟩),
  (.live ⟨27738, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,true,false,false,true]),
  (.live ⟨27739, by decide⟩, .live ⟨27740, by decide⟩),
  (.live ⟨27741, by decide⟩, .live ⟨27742, by decide⟩),
  (.live ⟨27743, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨27744, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨27745, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 20235) (.missing, .missing)
def part0 : List ℕ := [20235, 20236, 20237, 20238, 20239, 20240, 20241, 20242, 20243, 20244, 20245, 20246, 20247, 20248, 20249, 20250]
def part1 : List ℕ := [20251, 20252, 20253, 20254, 20255, 20256, 20257, 20258, 20259, 20260, 20261, 20262, 20263, 20264, 20265, 20266]
def part2 : List ℕ := [20267, 20268, 20269, 20270, 20271, 20272, 20273, 20274, 20275, 20276, 20277, 20278, 20279, 20280, 20281, 20282]
def part3 : List ℕ := [20283, 20284, 20285, 20286, 20287, 20288, 20289, 20290, 20291, 20292, 20293, 20294, 20295, 20296, 20297, 20298]
def part4 : List ℕ := [20299, 20300, 20301, 20302, 20303, 20304, 20305, 20306, 20307, 20308, 20309, 20310, 20311, 20312, 20313, 20314]
def part5 : List ℕ := [20315, 20316, 20317, 20318, 20319, 20320, 20321, 20322, 20323, 20324, 20325, 20326, 20327, 20328, 20329, 20330]
def part6 : List ℕ := [20331, 20332, 20333, 20334, 20335, 20336, 20337, 20338, 20339, 20340, 20341, 20342, 20343, 20344, 20345, 20346]
def part7 : List ℕ := [20347, 20348, 20349, 20350, 20351, 20352, 20353, 20354, 20355, 20356, 20357, 20358, 20359, 20360, 20361, 20362]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 20235 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 20235 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 20235 20363 := isem_of_all desc 28897 20235 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_20235
