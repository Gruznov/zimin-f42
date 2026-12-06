import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_13079`: IDs 13079 … 13206

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 13079 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_13079
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨13079, by decide⟩,⟨13080, by decide⟩,⟨13081, by decide⟩,⟨13082, by decide⟩,⟨13083, by decide⟩,⟨13084, by decide⟩,⟨13085, by decide⟩,⟨13086, by decide⟩,⟨13087, by decide⟩,⟨13088, by decide⟩,⟨13089, by decide⟩,⟨13090, by decide⟩,⟨13091, by decide⟩,⟨13092, by decide⟩,⟨13093, by decide⟩,⟨13094, by decide⟩]
def part1 : List (Fin 77381) := [⟨13095, by decide⟩,⟨13096, by decide⟩,⟨13097, by decide⟩,⟨13098, by decide⟩,⟨13099, by decide⟩,⟨13100, by decide⟩,⟨13101, by decide⟩,⟨13102, by decide⟩,⟨13103, by decide⟩,⟨13104, by decide⟩,⟨13105, by decide⟩,⟨13106, by decide⟩,⟨13107, by decide⟩,⟨13108, by decide⟩,⟨13109, by decide⟩,⟨13110, by decide⟩]
def part2 : List (Fin 77381) := [⟨13111, by decide⟩,⟨13112, by decide⟩,⟨13113, by decide⟩,⟨13114, by decide⟩,⟨13115, by decide⟩,⟨13116, by decide⟩,⟨13117, by decide⟩,⟨13118, by decide⟩,⟨13119, by decide⟩,⟨13120, by decide⟩,⟨13121, by decide⟩,⟨13122, by decide⟩,⟨13123, by decide⟩,⟨13124, by decide⟩,⟨13125, by decide⟩,⟨13126, by decide⟩]
def part3 : List (Fin 77381) := [⟨13127, by decide⟩,⟨13128, by decide⟩,⟨13129, by decide⟩,⟨13130, by decide⟩,⟨13131, by decide⟩,⟨13132, by decide⟩,⟨13133, by decide⟩,⟨13134, by decide⟩,⟨13135, by decide⟩,⟨13136, by decide⟩,⟨13137, by decide⟩,⟨13138, by decide⟩,⟨13139, by decide⟩,⟨13140, by decide⟩,⟨13141, by decide⟩,⟨13142, by decide⟩]
def part4 : List (Fin 77381) := [⟨13143, by decide⟩,⟨13144, by decide⟩,⟨13145, by decide⟩,⟨13146, by decide⟩,⟨13147, by decide⟩,⟨13148, by decide⟩,⟨13149, by decide⟩,⟨13150, by decide⟩,⟨13151, by decide⟩,⟨13152, by decide⟩,⟨13153, by decide⟩,⟨13154, by decide⟩,⟨13155, by decide⟩,⟨13156, by decide⟩,⟨13157, by decide⟩,⟨13158, by decide⟩]
def part5 : List (Fin 77381) := [⟨13159, by decide⟩,⟨13160, by decide⟩,⟨13161, by decide⟩,⟨13162, by decide⟩,⟨13163, by decide⟩,⟨13164, by decide⟩,⟨13165, by decide⟩,⟨13166, by decide⟩,⟨13167, by decide⟩,⟨13168, by decide⟩,⟨13169, by decide⟩,⟨13170, by decide⟩,⟨13171, by decide⟩,⟨13172, by decide⟩,⟨13173, by decide⟩,⟨13174, by decide⟩]
def part6 : List (Fin 77381) := [⟨13175, by decide⟩,⟨13176, by decide⟩,⟨13177, by decide⟩,⟨13178, by decide⟩,⟨13179, by decide⟩,⟨13180, by decide⟩,⟨13181, by decide⟩,⟨13182, by decide⟩,⟨13183, by decide⟩,⟨13184, by decide⟩,⟨13185, by decide⟩,⟨13186, by decide⟩,⟨13187, by decide⟩,⟨13188, by decide⟩,⟨13189, by decide⟩,⟨13190, by decide⟩]
def part7 : List (Fin 77381) := [⟨13191, by decide⟩,⟨13192, by decide⟩,⟨13193, by decide⟩,⟨13194, by decide⟩,⟨13195, by decide⟩,⟨13196, by decide⟩,⟨13197, by decide⟩,⟨13198, by decide⟩,⟨13199, by decide⟩,⟨13200, by decide⟩,⟨13201, by decide⟩,⟨13202, by decide⟩,⟨13203, by decide⟩,⟨13204, by decide⟩,⟨13205, by decide⟩,⟨13206, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 13079 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 13079 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_13079
