import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_19595`: parents 19595 … 19722

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 19595 19723` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_19595
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨26757, by decide⟩, .live ⟨26758, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨26759, by decide⟩),
  (.live ⟨26760, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨26761, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨26762, by decide⟩, .live ⟨26763, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨26764, by decide⟩),
  (.live ⟨26765, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨26766, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨26767, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨26768, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨26769, by decide⟩),
  (.live ⟨26770, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨26771, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨26772, by decide⟩, .live ⟨26773, by decide⟩),
  (.live ⟨26774, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨26775, by decide⟩, .live ⟨26776, by decide⟩),
  (.live ⟨26777, by decide⟩, .live ⟨26778, by decide⟩),
  (.live ⟨26779, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨26780, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨26781, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨26782, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.live ⟨26783, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨26784, by decide⟩),
  (.live ⟨26785, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨26786, by decide⟩, .live ⟨26787, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨26788, by decide⟩),
  (.live ⟨26789, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.live ⟨26790, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨26791, by decide⟩, .live ⟨26792, by decide⟩),
  (.live ⟨26793, by decide⟩, .live ⟨26794, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨26795, by decide⟩),
  (.live ⟨26796, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨26797, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨26798, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨26799, by decide⟩, .live ⟨26800, by decide⟩),
  (.live ⟨26801, by decide⟩, .live ⟨26802, by decide⟩),
  (.live ⟨26803, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false,true]),
  (.live ⟨26804, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨26805, by decide⟩, .live ⟨26806, by decide⟩),
  (.live ⟨26807, by decide⟩, .live ⟨26808, by decide⟩),
  (.live ⟨26809, by decide⟩, .live ⟨26810, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨26811, by decide⟩),
  (.live ⟨26812, by decide⟩, .live ⟨26813, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨26814, by decide⟩),
  (.live ⟨26815, by decide⟩, .live ⟨26816, by decide⟩),
  (.live ⟨26817, by decide⟩, .live ⟨26818, by decide⟩),
  (.live ⟨26819, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨26820, by decide⟩, .live ⟨26821, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨26822, by decide⟩),
  (.live ⟨26823, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨26824, by decide⟩, .live ⟨26825, by decide⟩),
  (.live ⟨26826, by decide⟩, .live ⟨26827, by decide⟩),
  (.live ⟨26828, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨26829, by decide⟩, .live ⟨26830, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨26831, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨26832, by decide⟩),
  (.live ⟨26833, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨26834, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨26835, by decide⟩, .live ⟨26836, by decide⟩),
  (.live ⟨26837, by decide⟩, .live ⟨26838, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨26839, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨26840, by decide⟩),
  (.live ⟨26841, by decide⟩, .live ⟨26842, by decide⟩),
  (.live ⟨26843, by decide⟩, .live ⟨26844, by decide⟩),
  (.live ⟨26845, by decide⟩, .live ⟨26846, by decide⟩),
  (.live ⟨26847, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨26848, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨26849, by decide⟩),
  (.live ⟨26850, by decide⟩, .live ⟨26851, by decide⟩),
  (.live ⟨26852, by decide⟩, .live ⟨26853, by decide⟩),
  (.live ⟨26854, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨26855, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨26856, by decide⟩),
  (.live ⟨26857, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨26858, by decide⟩, .live ⟨26859, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨26860, by decide⟩),
  (.live ⟨26861, by decide⟩, .live ⟨26862, by decide⟩),
  (.live ⟨26863, by decide⟩, .live ⟨26864, by decide⟩),
  (.live ⟨26865, by decide⟩, .live ⟨26866, by decide⟩),
  (.live ⟨26867, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨26868, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨26869, by decide⟩),
  (.live ⟨26870, by decide⟩, .live ⟨26871, by decide⟩),
  (.live ⟨26872, by decide⟩, .live ⟨26873, by decide⟩),
  (.live ⟨26874, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨26875, by decide⟩),
  (.live ⟨26876, by decide⟩, .live ⟨26877, by decide⟩),
  (.live ⟨26878, by decide⟩, .live ⟨26879, by decide⟩),
  (.live ⟨26880, by decide⟩, .live ⟨26881, by decide⟩),
  (.live ⟨26882, by decide⟩, .live ⟨26883, by decide⟩),
  (.live ⟨26884, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨26885, by decide⟩),
  (.live ⟨26886, by decide⟩, .live ⟨26887, by decide⟩),
  (.live ⟨26888, by decide⟩, .live ⟨26889, by decide⟩),
  (.live ⟨26890, by decide⟩, .live ⟨26891, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨26892, by decide⟩),
  (.live ⟨26893, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨26894, by decide⟩, .live ⟨26895, by decide⟩),
  (.live ⟨26896, by decide⟩, .live ⟨26897, by decide⟩),
  (.live ⟨26898, by decide⟩, .live ⟨26899, by decide⟩),
  (.live ⟨26900, by decide⟩, .live ⟨26901, by decide⟩),
  (.live ⟨26902, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨26903, by decide⟩),
  (.live ⟨26904, by decide⟩, .live ⟨26905, by decide⟩),
  (.live ⟨26906, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨26907, by decide⟩),
  (.live ⟨26908, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨26909, by decide⟩, .live ⟨26910, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨26911, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .live ⟨26912, by decide⟩),
  (.live ⟨26913, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨26914, by decide⟩, .live ⟨26915, by decide⟩),
  (.live ⟨26916, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨26917, by decide⟩, .live ⟨26918, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨26919, by decide⟩),
  (.live ⟨26920, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨26921, by decide⟩, .live ⟨26922, by decide⟩),
  (.live ⟨26923, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨26924, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .live ⟨26925, by decide⟩),
  (.live ⟨26926, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨26927, by decide⟩, .live ⟨26928, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨26929, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 19595) (.missing, .missing)
def part0 : List ℕ := [19595, 19596, 19597, 19598, 19599, 19600, 19601, 19602, 19603, 19604, 19605, 19606, 19607, 19608, 19609, 19610]
def part1 : List ℕ := [19611, 19612, 19613, 19614, 19615, 19616, 19617, 19618, 19619, 19620, 19621, 19622, 19623, 19624, 19625, 19626]
def part2 : List ℕ := [19627, 19628, 19629, 19630, 19631, 19632, 19633, 19634, 19635, 19636, 19637, 19638, 19639, 19640, 19641, 19642]
def part3 : List ℕ := [19643, 19644, 19645, 19646, 19647, 19648, 19649, 19650, 19651, 19652, 19653, 19654, 19655, 19656, 19657, 19658]
def part4 : List ℕ := [19659, 19660, 19661, 19662, 19663, 19664, 19665, 19666, 19667, 19668, 19669, 19670, 19671, 19672, 19673, 19674]
def part5 : List ℕ := [19675, 19676, 19677, 19678, 19679, 19680, 19681, 19682, 19683, 19684, 19685, 19686, 19687, 19688, 19689, 19690]
def part6 : List ℕ := [19691, 19692, 19693, 19694, 19695, 19696, 19697, 19698, 19699, 19700, 19701, 19702, 19703, 19704, 19705, 19706]
def part7 : List ℕ := [19707, 19708, 19709, 19710, 19711, 19712, 19713, 19714, 19715, 19716, 19717, 19718, 19719, 19720, 19721, 19722]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 19595 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 19595 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 19595 19723 := isem_of_all desc 28897 19595 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_19595
