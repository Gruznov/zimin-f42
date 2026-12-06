import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_13719`: parents 13719 … 13846

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 13719 13847` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_13719
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨19549, by decide⟩),
  (.live ⟨19550, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨19551, by decide⟩),
  (.live ⟨19552, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨19553, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨19554, by decide⟩, .live ⟨19555, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨19556, by decide⟩),
  (.live ⟨19557, by decide⟩, .live ⟨19558, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨19559, by decide⟩),
  (.live ⟨19560, by decide⟩, .live ⟨19561, by decide⟩),
  (.live ⟨19562, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,false,false]⟩ [true,false,true,true,true,false,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨19563, by decide⟩, .live ⟨19564, by decide⟩),
  (.live ⟨19565, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨19566, by decide⟩),
  (.live ⟨19567, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.live ⟨19568, by decide⟩, .live ⟨19569, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨19570, by decide⟩),
  (.live ⟨19571, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨19572, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨19573, by decide⟩, .live ⟨19574, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨19575, by decide⟩),
  (.live ⟨19576, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨19577, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨19578, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨19579, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨19580, by decide⟩),
  (.live ⟨19581, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨19582, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨19583, by decide⟩, .live ⟨19584, by decide⟩),
  (.live ⟨19585, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨19586, by decide⟩, .live ⟨19587, by decide⟩),
  (.live ⟨19588, by decide⟩, .live ⟨19589, by decide⟩),
  (.live ⟨19590, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨19591, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨19592, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨19593, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.live ⟨19594, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨19595, by decide⟩),
  (.live ⟨19596, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨19597, by decide⟩, .live ⟨19598, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨19599, by decide⟩),
  (.live ⟨19600, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.live ⟨19601, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨19602, by decide⟩, .live ⟨19603, by decide⟩),
  (.live ⟨19604, by decide⟩, .live ⟨19605, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨19606, by decide⟩),
  (.live ⟨19607, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨19608, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨19609, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨19610, by decide⟩, .live ⟨19611, by decide⟩),
  (.live ⟨19612, by decide⟩, .live ⟨19613, by decide⟩),
  (.live ⟨19614, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true]),
  (.live ⟨19615, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨19616, by decide⟩, .live ⟨19617, by decide⟩),
  (.live ⟨19618, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.live ⟨19619, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨19620, by decide⟩),
  (.live ⟨19621, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.live ⟨19622, by decide⟩, .live ⟨19623, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨19624, by decide⟩),
  (.live ⟨19625, by decide⟩, .live ⟨19626, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨19627, by decide⟩),
  (.live ⟨19628, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.live ⟨19629, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨19630, by decide⟩, .live ⟨19631, by decide⟩),
  (.live ⟨19632, by decide⟩, .live ⟨19633, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨19634, by decide⟩),
  (.live ⟨19635, by decide⟩, .live ⟨19636, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨19637, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨19638, by decide⟩),
  (.live ⟨19639, by decide⟩, .live ⟨19640, by decide⟩),
  (.live ⟨19641, by decide⟩, .live ⟨19642, by decide⟩),
  (.live ⟨19643, by decide⟩, .live ⟨19644, by decide⟩),
  (.live ⟨19645, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨19646, by decide⟩, .live ⟨19647, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨19648, by decide⟩),
  (.live ⟨19649, by decide⟩, .live ⟨19650, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨19651, by decide⟩),
  (.live ⟨19652, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨19653, by decide⟩, .live ⟨19654, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨19655, by decide⟩),
  (.live ⟨19656, by decide⟩, .live ⟨19657, by decide⟩),
  (.live ⟨19658, by decide⟩, .live ⟨19659, by decide⟩),
  (.live ⟨19660, by decide⟩, .live ⟨19661, by decide⟩),
  (.live ⟨19662, by decide⟩, .live ⟨19663, by decide⟩),
  (.live ⟨19664, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨19665, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨19666, by decide⟩),
  (.live ⟨19667, by decide⟩, .live ⟨19668, by decide⟩),
  (.live ⟨19669, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨19670, by decide⟩, .live ⟨19671, by decide⟩),
  (.live ⟨19672, by decide⟩, .live ⟨19673, by decide⟩),
  (.live ⟨19674, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨19675, by decide⟩),
  (.live ⟨19676, by decide⟩, .live ⟨19677, by decide⟩),
  (.live ⟨19678, by decide⟩, .live ⟨19679, by decide⟩),
  (.live ⟨19680, by decide⟩, .live ⟨19681, by decide⟩),
  (.live ⟨19682, by decide⟩, .live ⟨19683, by decide⟩),
  (.live ⟨19684, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨19685, by decide⟩),
  (.live ⟨19686, by decide⟩, .live ⟨19687, by decide⟩),
  (.live ⟨19688, by decide⟩, .live ⟨19689, by decide⟩),
  (.live ⟨19690, by decide⟩, .live ⟨19691, by decide⟩),
  (.live ⟨19692, by decide⟩, .live ⟨19693, by decide⟩),
  (.live ⟨19694, by decide⟩, .live ⟨19695, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨19696, by decide⟩),
  (.live ⟨19697, by decide⟩, .live ⟨19698, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨19699, by decide⟩),
  (.live ⟨19700, by decide⟩, .live ⟨19701, by decide⟩),
  (.live ⟨19702, by decide⟩, .live ⟨19703, by decide⟩),
  (.live ⟨19704, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨19705, by decide⟩, .live ⟨19706, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨19707, by decide⟩),
  (.live ⟨19708, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨19709, by decide⟩, .live ⟨19710, by decide⟩),
  (.live ⟨19711, by decide⟩, .live ⟨19712, by decide⟩),
  (.live ⟨19713, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨19714, by decide⟩, .live ⟨19715, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨19716, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨19717, by decide⟩),
  (.live ⟨19718, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨19719, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨19720, by decide⟩, .live ⟨19721, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 13719) (.missing, .missing)
def part0 : List ℕ := [13719, 13720, 13721, 13722, 13723, 13724, 13725, 13726, 13727, 13728, 13729, 13730, 13731, 13732, 13733, 13734]
def part1 : List ℕ := [13735, 13736, 13737, 13738, 13739, 13740, 13741, 13742, 13743, 13744, 13745, 13746, 13747, 13748, 13749, 13750]
def part2 : List ℕ := [13751, 13752, 13753, 13754, 13755, 13756, 13757, 13758, 13759, 13760, 13761, 13762, 13763, 13764, 13765, 13766]
def part3 : List ℕ := [13767, 13768, 13769, 13770, 13771, 13772, 13773, 13774, 13775, 13776, 13777, 13778, 13779, 13780, 13781, 13782]
def part4 : List ℕ := [13783, 13784, 13785, 13786, 13787, 13788, 13789, 13790, 13791, 13792, 13793, 13794, 13795, 13796, 13797, 13798]
def part5 : List ℕ := [13799, 13800, 13801, 13802, 13803, 13804, 13805, 13806, 13807, 13808, 13809, 13810, 13811, 13812, 13813, 13814]
def part6 : List ℕ := [13815, 13816, 13817, 13818, 13819, 13820, 13821, 13822, 13823, 13824, 13825, 13826, 13827, 13828, 13829, 13830]
def part7 : List ℕ := [13831, 13832, 13833, 13834, 13835, 13836, 13837, 13838, 13839, 13840, 13841, 13842, 13843, 13844, 13845, 13846]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 13719 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 13719 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 13719 13847 := isem_of_all desc 21353 13719 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_13719
