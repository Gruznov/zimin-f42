import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B23_71803`: parents 71803 … 71866

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 75037
(`brOkD desc 75037`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 75037 71803 71867` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B23_71803
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨74685, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨74686, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74687, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨74688, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨74689, by decide⟩, .live ⟨74690, by decide⟩),
  (.live ⟨74691, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false,true,false,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨74692, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨74693, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,false,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨74694, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,true,false,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨74695, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨74696, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨74697, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨74698, by decide⟩, .live ⟨74699, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,true,false,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨74700, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨74701, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨74702, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,false,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨74703, by decide⟩, .live ⟨74704, by decide⟩),
  (.live ⟨74705, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,true,false,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨74706, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨74707, by decide⟩, .live ⟨74708, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨74709, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨74710, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨74711, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨74712, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨74713, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨74714, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨74715, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨74716, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 71803) (.missing, .missing)
def part0 : List ℕ := [71803, 71804, 71805, 71806, 71807, 71808, 71809, 71810]
def part1 : List ℕ := [71811, 71812, 71813, 71814, 71815, 71816, 71817, 71818]
def part2 : List ℕ := [71819, 71820, 71821, 71822, 71823, 71824, 71825, 71826]
def part3 : List ℕ := [71827, 71828, 71829, 71830, 71831, 71832, 71833, 71834]
def part4 : List ℕ := [71835, 71836, 71837, 71838, 71839, 71840, 71841, 71842]
def part5 : List ℕ := [71843, 71844, 71845, 71846, 71847, 71848, 71849, 71850]
def part6 : List ℕ := [71851, 71852, 71853, 71854, 71855, 71856, 71857, 71858]
def part7 : List ℕ := [71859, 71860, 71861, 71862, 71863, 71864, 71865, 71866]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 71803 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 75037) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 75037) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 75037) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 75037) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 75037) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 75037) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 75037) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 75037) = true := by decide +kernel
theorem chunk_checked : (List.range' 71803 64).all (brOkD desc 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 75037) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 75037) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 75037) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 75037) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 75037) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 75037) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 75037) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 75037 71803 71867 := isem_of_all desc 75037 71803 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B23_71803
