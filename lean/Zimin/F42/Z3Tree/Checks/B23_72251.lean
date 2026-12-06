import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B23_72251`: parents 72251 … 72314

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 75037
(`brOkD desc 75037`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 75037 72251 72315` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B23_72251
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨74958, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨74959, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74960, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨74961, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨74962, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,true,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨74963, by decide⟩, .live ⟨74964, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨74965, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨74966, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨74967, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨74968, by decide⟩, .live ⟨74969, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨74970, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨74971, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨74972, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨74973, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74974, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨74975, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨74976, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨74977, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨74978, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨74979, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨74980, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨74981, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨74982, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨74983, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨74984, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨74985, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74986, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨74987, by decide⟩, .live ⟨74988, by decide⟩),
  (.live ⟨74989, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨74990, by decide⟩, .live ⟨74991, by decide⟩),
  (.live ⟨74992, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨74993, by decide⟩, .live ⟨74994, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 72251) (.missing, .missing)
def part0 : List ℕ := [72251, 72252, 72253, 72254, 72255, 72256, 72257, 72258]
def part1 : List ℕ := [72259, 72260, 72261, 72262, 72263, 72264, 72265, 72266]
def part2 : List ℕ := [72267, 72268, 72269, 72270, 72271, 72272, 72273, 72274]
def part3 : List ℕ := [72275, 72276, 72277, 72278, 72279, 72280, 72281, 72282]
def part4 : List ℕ := [72283, 72284, 72285, 72286, 72287, 72288, 72289, 72290]
def part5 : List ℕ := [72291, 72292, 72293, 72294, 72295, 72296, 72297, 72298]
def part6 : List ℕ := [72299, 72300, 72301, 72302, 72303, 72304, 72305, 72306]
def part7 : List ℕ := [72307, 72308, 72309, 72310, 72311, 72312, 72313, 72314]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 72251 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 75037) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 75037) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 75037) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 75037) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 75037) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 75037) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 75037) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 75037) = true := by decide +kernel
theorem chunk_checked : (List.range' 72251 64).all (brOkD desc 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 75037) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 75037) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 75037) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 75037) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 75037) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 75037) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 75037) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 75037 72251 72315 := isem_of_all desc 75037 72251 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B23_72251
