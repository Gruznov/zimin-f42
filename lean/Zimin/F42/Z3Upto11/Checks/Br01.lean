import Zimin.F42.Z3Upto11.Rows

/-!
# Z3Upto11 — check module `Br01`: IDs 128 … 255

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) and every live
child below 2559 (`brOkN`), over `List.range' 128 128`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto11.Checks.Br01
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]
def part1 : List ℕ := [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]
def part2 : List ℕ := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175]
def part3 : List ℕ := [176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191]
def part4 : List ℕ := [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207]
def part5 : List ℕ := [208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223]
def part6 : List ℕ := [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]
def part7 : List ℕ := [240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 128 128 := by decide
theorem part0_checked : part0.all brOkN = true := by decide
theorem part1_checked : part1.all brOkN = true := by decide
theorem part2_checked : part2.all brOkN = true := by decide
theorem part3_checked : part3.all brOkN = true := by decide
theorem part4_checked : part4.all brOkN = true := by decide
theorem part5_checked : part5.all brOkN = true := by decide
theorem part6_checked : part6.all brOkN = true := by decide
theorem part7_checked : part7.all brOkN = true := by decide
theorem chunk_checked : (List.range' 128 128).all brOkN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkN part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true brOkN part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true brOkN part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true brOkN part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true brOkN part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true brOkN part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true brOkN part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto11.Checks.Br01
