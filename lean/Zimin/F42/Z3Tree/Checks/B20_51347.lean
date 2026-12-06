import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_51347`: parents 51347 … 51410

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 51347 51411` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_51347
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨59233, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨59234, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨59235, by decide⟩, .live ⟨59236, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,false,true,false], .live ⟨59237, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨59238, by decide⟩, .live ⟨59239, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false,true,false], .live ⟨59240, by decide⟩),
  (.live ⟨59241, by decide⟩, .live ⟨59242, by decide⟩),
  (.live ⟨59243, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨59244, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨59245, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨59246, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨59247, by decide⟩, .live ⟨59248, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨59249, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨59250, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨59251, by decide⟩, .live ⟨59252, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨59253, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨59254, by decide⟩, .live ⟨59255, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨59256, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨59257, by decide⟩),
  (.live ⟨59258, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨59259, by decide⟩, .live ⟨59260, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨59261, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨59262, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨59263, by decide⟩, .live ⟨59264, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨59265, by decide⟩),
  (.live ⟨59266, by decide⟩, .live ⟨59267, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false], .live ⟨59268, by decide⟩),
  (.live ⟨59269, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨59270, by decide⟩, .live ⟨59271, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨59272, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨59273, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨59274, by decide⟩, .live ⟨59275, by decide⟩),
  (.live ⟨59276, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨59277, by decide⟩, .live ⟨59278, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨59279, by decide⟩),
  (.live ⟨59280, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨59281, by decide⟩, .live ⟨59282, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨59283, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨59284, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨59285, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨59286, by decide⟩, .live ⟨59287, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨59288, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨59289, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨59290, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 51347) (.missing, .missing)
def part0 : List ℕ := [51347, 51348, 51349, 51350, 51351, 51352, 51353, 51354]
def part1 : List ℕ := [51355, 51356, 51357, 51358, 51359, 51360, 51361, 51362]
def part2 : List ℕ := [51363, 51364, 51365, 51366, 51367, 51368, 51369, 51370]
def part3 : List ℕ := [51371, 51372, 51373, 51374, 51375, 51376, 51377, 51378]
def part4 : List ℕ := [51379, 51380, 51381, 51382, 51383, 51384, 51385, 51386]
def part5 : List ℕ := [51387, 51388, 51389, 51390, 51391, 51392, 51393, 51394]
def part6 : List ℕ := [51395, 51396, 51397, 51398, 51399, 51400, 51401, 51402]
def part7 : List ℕ := [51403, 51404, 51405, 51406, 51407, 51408, 51409, 51410]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 51347 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 51347 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 51347 51411 := isem_of_all desc 62275 51347 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_51347
