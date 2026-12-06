import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_53203`: parents 53203 … 53266

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 53203 53267` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_53203
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨60883, by decide⟩),
  (.live ⟨60884, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨60885, by decide⟩, .live ⟨60886, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨60887, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨60888, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨60889, by decide⟩),
  (.live ⟨60890, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨60891, by decide⟩, .live ⟨60892, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,false], .live ⟨60893, by decide⟩),
  (.live ⟨60894, by decide⟩, .live ⟨60895, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,true,false], .live ⟨60896, by decide⟩),
  (.live ⟨60897, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨60898, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨60899, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨60900, by decide⟩, .live ⟨60901, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨60902, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨60903, by decide⟩, .live ⟨60904, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨60905, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨60906, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨60907, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨60908, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨60909, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨60910, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨60911, by decide⟩),
  (.live ⟨60912, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨60913, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,true,true,true,false,false,false,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨60914, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨60915, by decide⟩),
  (.live ⟨60916, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨60917, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨60918, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨60919, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨60920, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨60921, by decide⟩, .live ⟨60922, by decide⟩),
  (.live ⟨60923, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨60924, by decide⟩, .live ⟨60925, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨60926, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨60927, by decide⟩, .live ⟨60928, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨60929, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨60930, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨60931, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨60932, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨60933, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨60934, by decide⟩, .live ⟨60935, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨60936, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 53203) (.missing, .missing)
def part0 : List ℕ := [53203, 53204, 53205, 53206, 53207, 53208, 53209, 53210]
def part1 : List ℕ := [53211, 53212, 53213, 53214, 53215, 53216, 53217, 53218]
def part2 : List ℕ := [53219, 53220, 53221, 53222, 53223, 53224, 53225, 53226]
def part3 : List ℕ := [53227, 53228, 53229, 53230, 53231, 53232, 53233, 53234]
def part4 : List ℕ := [53235, 53236, 53237, 53238, 53239, 53240, 53241, 53242]
def part5 : List ℕ := [53243, 53244, 53245, 53246, 53247, 53248, 53249, 53250]
def part6 : List ℕ := [53251, 53252, 53253, 53254, 53255, 53256, 53257, 53258]
def part7 : List ℕ := [53259, 53260, 53261, 53262, 53263, 53264, 53265, 53266]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 53203 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 53203 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 53203 53267 := isem_of_all desc 62275 53203 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_53203
