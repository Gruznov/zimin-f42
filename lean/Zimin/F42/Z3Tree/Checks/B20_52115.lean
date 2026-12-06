import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_52115`: parents 52115 … 52178

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 52115 52179` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_52115
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨59860, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨59861, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨59862, by decide⟩, .live ⟨59863, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨59864, by decide⟩),
  (.live ⟨59865, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨59866, by decide⟩, .live ⟨59867, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨59868, by decide⟩),
  (.live ⟨59869, by decide⟩, .live ⟨59870, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨59871, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨59872, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨59873, by decide⟩, .live ⟨59874, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨59875, by decide⟩),
  (.live ⟨59876, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨59877, by decide⟩, .live ⟨59878, by decide⟩),
  (.live ⟨59879, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨59880, by decide⟩, .live ⟨59881, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨59882, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨59883, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨59884, by decide⟩, .live ⟨59885, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨59886, by decide⟩),
  (.live ⟨59887, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨59888, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨59889, by decide⟩, .live ⟨59890, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨59891, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨59892, by decide⟩, .live ⟨59893, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨59894, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨59895, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨59896, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨59897, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨59898, by decide⟩),
  (.live ⟨59899, by decide⟩, .live ⟨59900, by decide⟩),
  (.live ⟨59901, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨59902, by decide⟩, .live ⟨59903, by decide⟩),
  (.live ⟨59904, by decide⟩, .live ⟨59905, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨59906, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨59907, by decide⟩, .live ⟨59908, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨59909, by decide⟩),
  (.live ⟨59910, by decide⟩, .live ⟨59911, by decide⟩),
  (.live ⟨59912, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨59913, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨59914, by decide⟩, .live ⟨59915, by decide⟩),
  (.live ⟨59916, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨59917, by decide⟩),
  (.live ⟨59918, by decide⟩, .live ⟨59919, by decide⟩),
  (.live ⟨59920, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨59921, by decide⟩, .live ⟨59922, by decide⟩),
  (.live ⟨59923, by decide⟩, .live ⟨59924, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 52115) (.missing, .missing)
def part0 : List ℕ := [52115, 52116, 52117, 52118, 52119, 52120, 52121, 52122]
def part1 : List ℕ := [52123, 52124, 52125, 52126, 52127, 52128, 52129, 52130]
def part2 : List ℕ := [52131, 52132, 52133, 52134, 52135, 52136, 52137, 52138]
def part3 : List ℕ := [52139, 52140, 52141, 52142, 52143, 52144, 52145, 52146]
def part4 : List ℕ := [52147, 52148, 52149, 52150, 52151, 52152, 52153, 52154]
def part5 : List ℕ := [52155, 52156, 52157, 52158, 52159, 52160, 52161, 52162]
def part6 : List ℕ := [52163, 52164, 52165, 52166, 52167, 52168, 52169, 52170]
def part7 : List ℕ := [52171, 52172, 52173, 52174, 52175, 52176, 52177, 52178]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 52115 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 52115 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 52115 52179 := isem_of_all desc 62275 52115 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_52115
