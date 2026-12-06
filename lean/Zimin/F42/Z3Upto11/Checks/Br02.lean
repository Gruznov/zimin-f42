import Zimin.F42.Z3Upto11.Rows

/-!
# Z3Upto11 — check module `Br02`: IDs 256 … 383

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) and every live
child below 2559 (`brOkN`), over `List.range' 256 128`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto11.Checks.Br02
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271]
def part1 : List ℕ := [272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287]
def part2 : List ℕ := [288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303]
def part3 : List ℕ := [304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319]
def part4 : List ℕ := [320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335]
def part5 : List ℕ := [336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351]
def part6 : List ℕ := [352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367]
def part7 : List ℕ := [368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 256 128 := by decide
theorem part0_checked : part0.all brOkN = true := by decide
theorem part1_checked : part1.all brOkN = true := by decide
theorem part2_checked : part2.all brOkN = true := by decide
theorem part3_checked : part3.all brOkN = true := by decide
theorem part4_checked : part4.all brOkN = true := by decide
theorem part5_checked : part5.all brOkN = true := by decide
theorem part6_checked : part6.all brOkN = true := by decide
theorem part7_checked : part7.all brOkN = true := by decide
theorem chunk_checked : (List.range' 256 128).all brOkN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkN part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true brOkN part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true brOkN part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true brOkN part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true brOkN part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true brOkN part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true brOkN part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto11.Checks.Br02
