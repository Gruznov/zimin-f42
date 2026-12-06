import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B22_63235`: parents 63235 … 63298

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 72391
(`brOkD desc 72391`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 72391 63235 63299` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B22_63235
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨68854, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,true,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨68855, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨68856, by decide⟩, .live ⟨68857, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨68858, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨68859, by decide⟩, .live ⟨68860, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨68861, by decide⟩, .live ⟨68862, by decide⟩),
  (.live ⟨68863, by decide⟩, .live ⟨68864, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨68865, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68866, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨68867, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨68868, by decide⟩, .live ⟨68869, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨68870, by decide⟩),
  (.live ⟨68871, by decide⟩, .live ⟨68872, by decide⟩),
  (.live ⟨68873, by decide⟩, .live ⟨68874, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨68875, by decide⟩, .live ⟨68876, by decide⟩),
  (.live ⟨68877, by decide⟩, .live ⟨68878, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨68879, by decide⟩, .live ⟨68880, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨68881, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨68882, by decide⟩, .live ⟨68883, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68884, by decide⟩),
  (.live ⟨68885, by decide⟩, .live ⟨68886, by decide⟩),
  (.live ⟨68887, by decide⟩, .live ⟨68888, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨68889, by decide⟩, .live ⟨68890, by decide⟩),
  (.live ⟨68891, by decide⟩, .live ⟨68892, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨68893, by decide⟩),
  (.live ⟨68894, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨68895, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨68896, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨68897, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨68898, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨68899, by decide⟩, .live ⟨68900, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨68901, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨68902, by decide⟩, .live ⟨68903, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨68904, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨68905, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨68906, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨68907, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68908, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨68909, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨68910, by decide⟩, .live ⟨68911, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 63235) (.missing, .missing)
def part0 : List ℕ := [63235, 63236, 63237, 63238, 63239, 63240, 63241, 63242]
def part1 : List ℕ := [63243, 63244, 63245, 63246, 63247, 63248, 63249, 63250]
def part2 : List ℕ := [63251, 63252, 63253, 63254, 63255, 63256, 63257, 63258]
def part3 : List ℕ := [63259, 63260, 63261, 63262, 63263, 63264, 63265, 63266]
def part4 : List ℕ := [63267, 63268, 63269, 63270, 63271, 63272, 63273, 63274]
def part5 : List ℕ := [63275, 63276, 63277, 63278, 63279, 63280, 63281, 63282]
def part6 : List ℕ := [63283, 63284, 63285, 63286, 63287, 63288, 63289, 63290]
def part7 : List ℕ := [63291, 63292, 63293, 63294, 63295, 63296, 63297, 63298]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 63235 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 72391) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 72391) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 72391) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 72391) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 72391) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 72391) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 72391) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 72391) = true := by decide +kernel
theorem chunk_checked : (List.range' 63235 64).all (brOkD desc 72391) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 72391) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 72391) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 72391) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 72391) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 72391) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 72391) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 72391) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 72391 63235 63299 := isem_of_all desc 72391 63235 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B22_63235
