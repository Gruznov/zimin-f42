import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_24169`: IDs 24169 … 24296

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 24169 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_24169
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨24169, by decide⟩,⟨24170, by decide⟩,⟨24171, by decide⟩,⟨24172, by decide⟩,⟨24173, by decide⟩,⟨24174, by decide⟩,⟨24175, by decide⟩,⟨24176, by decide⟩,⟨24177, by decide⟩,⟨24178, by decide⟩,⟨24179, by decide⟩,⟨24180, by decide⟩,⟨24181, by decide⟩,⟨24182, by decide⟩,⟨24183, by decide⟩,⟨24184, by decide⟩]
def part1 : List (Fin 77381) := [⟨24185, by decide⟩,⟨24186, by decide⟩,⟨24187, by decide⟩,⟨24188, by decide⟩,⟨24189, by decide⟩,⟨24190, by decide⟩,⟨24191, by decide⟩,⟨24192, by decide⟩,⟨24193, by decide⟩,⟨24194, by decide⟩,⟨24195, by decide⟩,⟨24196, by decide⟩,⟨24197, by decide⟩,⟨24198, by decide⟩,⟨24199, by decide⟩,⟨24200, by decide⟩]
def part2 : List (Fin 77381) := [⟨24201, by decide⟩,⟨24202, by decide⟩,⟨24203, by decide⟩,⟨24204, by decide⟩,⟨24205, by decide⟩,⟨24206, by decide⟩,⟨24207, by decide⟩,⟨24208, by decide⟩,⟨24209, by decide⟩,⟨24210, by decide⟩,⟨24211, by decide⟩,⟨24212, by decide⟩,⟨24213, by decide⟩,⟨24214, by decide⟩,⟨24215, by decide⟩,⟨24216, by decide⟩]
def part3 : List (Fin 77381) := [⟨24217, by decide⟩,⟨24218, by decide⟩,⟨24219, by decide⟩,⟨24220, by decide⟩,⟨24221, by decide⟩,⟨24222, by decide⟩,⟨24223, by decide⟩,⟨24224, by decide⟩,⟨24225, by decide⟩,⟨24226, by decide⟩,⟨24227, by decide⟩,⟨24228, by decide⟩,⟨24229, by decide⟩,⟨24230, by decide⟩,⟨24231, by decide⟩,⟨24232, by decide⟩]
def part4 : List (Fin 77381) := [⟨24233, by decide⟩,⟨24234, by decide⟩,⟨24235, by decide⟩,⟨24236, by decide⟩,⟨24237, by decide⟩,⟨24238, by decide⟩,⟨24239, by decide⟩,⟨24240, by decide⟩,⟨24241, by decide⟩,⟨24242, by decide⟩,⟨24243, by decide⟩,⟨24244, by decide⟩,⟨24245, by decide⟩,⟨24246, by decide⟩,⟨24247, by decide⟩,⟨24248, by decide⟩]
def part5 : List (Fin 77381) := [⟨24249, by decide⟩,⟨24250, by decide⟩,⟨24251, by decide⟩,⟨24252, by decide⟩,⟨24253, by decide⟩,⟨24254, by decide⟩,⟨24255, by decide⟩,⟨24256, by decide⟩,⟨24257, by decide⟩,⟨24258, by decide⟩,⟨24259, by decide⟩,⟨24260, by decide⟩,⟨24261, by decide⟩,⟨24262, by decide⟩,⟨24263, by decide⟩,⟨24264, by decide⟩]
def part6 : List (Fin 77381) := [⟨24265, by decide⟩,⟨24266, by decide⟩,⟨24267, by decide⟩,⟨24268, by decide⟩,⟨24269, by decide⟩,⟨24270, by decide⟩,⟨24271, by decide⟩,⟨24272, by decide⟩,⟨24273, by decide⟩,⟨24274, by decide⟩,⟨24275, by decide⟩,⟨24276, by decide⟩,⟨24277, by decide⟩,⟨24278, by decide⟩,⟨24279, by decide⟩,⟨24280, by decide⟩]
def part7 : List (Fin 77381) := [⟨24281, by decide⟩,⟨24282, by decide⟩,⟨24283, by decide⟩,⟨24284, by decide⟩,⟨24285, by decide⟩,⟨24286, by decide⟩,⟨24287, by decide⟩,⟨24288, by decide⟩,⟨24289, by decide⟩,⟨24290, by decide⟩,⟨24291, by decide⟩,⟨24292, by decide⟩,⟨24293, by decide⟩,⟨24294, by decide⟩,⟨24295, by decide⟩,⟨24296, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 24169 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 24169 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_24169
