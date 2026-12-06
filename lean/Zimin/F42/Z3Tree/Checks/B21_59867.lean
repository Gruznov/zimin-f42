import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_59867`: parents 59867 … 59930

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 59867 59931` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_59867
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨66235, by decide⟩, .live ⟨66236, by decide⟩),
  (.live ⟨66237, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨66238, by decide⟩, .live ⟨66239, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨66240, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨66241, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨66242, by decide⟩, .live ⟨66243, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨66244, by decide⟩),
  (.live ⟨66245, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨66246, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨66247, by decide⟩, .live ⟨66248, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨66249, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨66250, by decide⟩, .live ⟨66251, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨66252, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨66253, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨66254, by decide⟩, .live ⟨66255, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨66256, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨66257, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨66258, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨66259, by decide⟩),
  (.live ⟨66260, by decide⟩, .live ⟨66261, by decide⟩),
  (.live ⟨66262, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨66263, by decide⟩, .live ⟨66264, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨66265, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨66266, by decide⟩, .live ⟨66267, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨66268, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨66269, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨66270, by decide⟩, .live ⟨66271, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨66272, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨66273, by decide⟩, .live ⟨66274, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨66275, by decide⟩),
  (.live ⟨66276, by decide⟩, .live ⟨66277, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨66278, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨66279, by decide⟩, .live ⟨66280, by decide⟩),
  (.live ⟨66281, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨66282, by decide⟩),
  (.live ⟨66283, by decide⟩, .live ⟨66284, by decide⟩),
  (.live ⟨66285, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨66286, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨66287, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨66288, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 59867) (.missing, .missing)
def part0 : List ℕ := [59867, 59868, 59869, 59870, 59871, 59872, 59873, 59874]
def part1 : List ℕ := [59875, 59876, 59877, 59878, 59879, 59880, 59881, 59882]
def part2 : List ℕ := [59883, 59884, 59885, 59886, 59887, 59888, 59889, 59890]
def part3 : List ℕ := [59891, 59892, 59893, 59894, 59895, 59896, 59897, 59898]
def part4 : List ℕ := [59899, 59900, 59901, 59902, 59903, 59904, 59905, 59906]
def part5 : List ℕ := [59907, 59908, 59909, 59910, 59911, 59912, 59913, 59914]
def part6 : List ℕ := [59915, 59916, 59917, 59918, 59919, 59920, 59921, 59922]
def part7 : List ℕ := [59923, 59924, 59925, 59926, 59927, 59928, 59929, 59930]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 59867 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 59867 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 59867 59931 := isem_of_all desc 68187 59867 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_59867
