import Zimin.F42.Z3Full.Table303

/-!
# Z3Full — node checks `Node16`: IDs 15115 … 15242

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over
`blockIds 15115 128`, proved in 8 explicit parts of at most 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Checks.Node16
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨15115, by decide⟩,⟨15116, by decide⟩,⟨15117, by decide⟩,⟨15118, by decide⟩,⟨15119, by decide⟩,⟨15120, by decide⟩,⟨15121, by decide⟩,⟨15122, by decide⟩,⟨15123, by decide⟩,⟨15124, by decide⟩,⟨15125, by decide⟩,⟨15126, by decide⟩,⟨15127, by decide⟩,⟨15128, by decide⟩,⟨15129, by decide⟩,⟨15130, by decide⟩]
def part1 : List (Fin 77381) := [⟨15131, by decide⟩,⟨15132, by decide⟩,⟨15133, by decide⟩,⟨15134, by decide⟩,⟨15135, by decide⟩,⟨15136, by decide⟩,⟨15137, by decide⟩,⟨15138, by decide⟩,⟨15139, by decide⟩,⟨15140, by decide⟩,⟨15141, by decide⟩,⟨15142, by decide⟩,⟨15143, by decide⟩,⟨15144, by decide⟩,⟨15145, by decide⟩,⟨15146, by decide⟩]
def part2 : List (Fin 77381) := [⟨15147, by decide⟩,⟨15148, by decide⟩,⟨15149, by decide⟩,⟨15150, by decide⟩,⟨15151, by decide⟩,⟨15152, by decide⟩,⟨15153, by decide⟩,⟨15154, by decide⟩,⟨15155, by decide⟩,⟨15156, by decide⟩,⟨15157, by decide⟩,⟨15158, by decide⟩,⟨15159, by decide⟩,⟨15160, by decide⟩,⟨15161, by decide⟩,⟨15162, by decide⟩]
def part3 : List (Fin 77381) := [⟨15163, by decide⟩,⟨15164, by decide⟩,⟨15165, by decide⟩,⟨15166, by decide⟩,⟨15167, by decide⟩,⟨15168, by decide⟩,⟨15169, by decide⟩,⟨15170, by decide⟩,⟨15171, by decide⟩,⟨15172, by decide⟩,⟨15173, by decide⟩,⟨15174, by decide⟩,⟨15175, by decide⟩,⟨15176, by decide⟩,⟨15177, by decide⟩,⟨15178, by decide⟩]
def part4 : List (Fin 77381) := [⟨15179, by decide⟩,⟨15180, by decide⟩,⟨15181, by decide⟩,⟨15182, by decide⟩,⟨15183, by decide⟩,⟨15184, by decide⟩,⟨15185, by decide⟩,⟨15186, by decide⟩,⟨15187, by decide⟩,⟨15188, by decide⟩,⟨15189, by decide⟩,⟨15190, by decide⟩,⟨15191, by decide⟩,⟨15192, by decide⟩,⟨15193, by decide⟩,⟨15194, by decide⟩]
def part5 : List (Fin 77381) := [⟨15195, by decide⟩,⟨15196, by decide⟩,⟨15197, by decide⟩,⟨15198, by decide⟩,⟨15199, by decide⟩,⟨15200, by decide⟩,⟨15201, by decide⟩,⟨15202, by decide⟩,⟨15203, by decide⟩,⟨15204, by decide⟩,⟨15205, by decide⟩,⟨15206, by decide⟩,⟨15207, by decide⟩,⟨15208, by decide⟩,⟨15209, by decide⟩,⟨15210, by decide⟩]
def part6 : List (Fin 77381) := [⟨15211, by decide⟩,⟨15212, by decide⟩,⟨15213, by decide⟩,⟨15214, by decide⟩,⟨15215, by decide⟩,⟨15216, by decide⟩,⟨15217, by decide⟩,⟨15218, by decide⟩,⟨15219, by decide⟩,⟨15220, by decide⟩,⟨15221, by decide⟩,⟨15222, by decide⟩,⟨15223, by decide⟩,⟨15224, by decide⟩,⟨15225, by decide⟩,⟨15226, by decide⟩]
def part7 : List (Fin 77381) := [⟨15227, by decide⟩,⟨15228, by decide⟩,⟨15229, by decide⟩,⟨15230, by decide⟩,⟨15231, by decide⟩,⟨15232, by decide⟩,⟨15233, by decide⟩,⟨15234, by decide⟩,⟨15235, by decide⟩,⟨15236, by decide⟩,⟨15237, by decide⟩,⟨15238, by decide⟩,⟨15239, by decide⟩,⟨15240, by decide⟩,⟨15241, by decide⟩,⟨15242, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 15115 128 := by decide
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 15115 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Full.Checks.Node16
