import Zimin.F42.Z3Upto11.Rows

/-!
# Z3Upto11 — check module `Br03`: IDs 384 … 511

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) and every live
child below 2559 (`brOkN`), over `List.range' 384 128`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto11.Checks.Br03
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399]
def part1 : List ℕ := [400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415]
def part2 : List ℕ := [416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431]
def part3 : List ℕ := [432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447]
def part4 : List ℕ := [448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463]
def part5 : List ℕ := [464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479]
def part6 : List ℕ := [480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495]
def part7 : List ℕ := [496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 384 128 := by decide
theorem part0_checked : part0.all brOkN = true := by decide
theorem part1_checked : part1.all brOkN = true := by decide
theorem part2_checked : part2.all brOkN = true := by decide
theorem part3_checked : part3.all brOkN = true := by decide
theorem part4_checked : part4.all brOkN = true := by decide
theorem part5_checked : part5.all brOkN = true := by decide
theorem part6_checked : part6.all brOkN = true := by decide
theorem part7_checked : part7.all brOkN = true := by decide
theorem chunk_checked : (List.range' 384 128).all brOkN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkN part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true brOkN part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true brOkN part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true brOkN part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true brOkN part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true brOkN part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true brOkN part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto11.Checks.Br03
