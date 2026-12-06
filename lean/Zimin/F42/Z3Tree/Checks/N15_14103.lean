import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_14103`: IDs 14103 … 14230

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 14103 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_14103
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨14103, by decide⟩,⟨14104, by decide⟩,⟨14105, by decide⟩,⟨14106, by decide⟩,⟨14107, by decide⟩,⟨14108, by decide⟩,⟨14109, by decide⟩,⟨14110, by decide⟩,⟨14111, by decide⟩,⟨14112, by decide⟩,⟨14113, by decide⟩,⟨14114, by decide⟩,⟨14115, by decide⟩,⟨14116, by decide⟩,⟨14117, by decide⟩,⟨14118, by decide⟩]
def part1 : List (Fin 77381) := [⟨14119, by decide⟩,⟨14120, by decide⟩,⟨14121, by decide⟩,⟨14122, by decide⟩,⟨14123, by decide⟩,⟨14124, by decide⟩,⟨14125, by decide⟩,⟨14126, by decide⟩,⟨14127, by decide⟩,⟨14128, by decide⟩,⟨14129, by decide⟩,⟨14130, by decide⟩,⟨14131, by decide⟩,⟨14132, by decide⟩,⟨14133, by decide⟩,⟨14134, by decide⟩]
def part2 : List (Fin 77381) := [⟨14135, by decide⟩,⟨14136, by decide⟩,⟨14137, by decide⟩,⟨14138, by decide⟩,⟨14139, by decide⟩,⟨14140, by decide⟩,⟨14141, by decide⟩,⟨14142, by decide⟩,⟨14143, by decide⟩,⟨14144, by decide⟩,⟨14145, by decide⟩,⟨14146, by decide⟩,⟨14147, by decide⟩,⟨14148, by decide⟩,⟨14149, by decide⟩,⟨14150, by decide⟩]
def part3 : List (Fin 77381) := [⟨14151, by decide⟩,⟨14152, by decide⟩,⟨14153, by decide⟩,⟨14154, by decide⟩,⟨14155, by decide⟩,⟨14156, by decide⟩,⟨14157, by decide⟩,⟨14158, by decide⟩,⟨14159, by decide⟩,⟨14160, by decide⟩,⟨14161, by decide⟩,⟨14162, by decide⟩,⟨14163, by decide⟩,⟨14164, by decide⟩,⟨14165, by decide⟩,⟨14166, by decide⟩]
def part4 : List (Fin 77381) := [⟨14167, by decide⟩,⟨14168, by decide⟩,⟨14169, by decide⟩,⟨14170, by decide⟩,⟨14171, by decide⟩,⟨14172, by decide⟩,⟨14173, by decide⟩,⟨14174, by decide⟩,⟨14175, by decide⟩,⟨14176, by decide⟩,⟨14177, by decide⟩,⟨14178, by decide⟩,⟨14179, by decide⟩,⟨14180, by decide⟩,⟨14181, by decide⟩,⟨14182, by decide⟩]
def part5 : List (Fin 77381) := [⟨14183, by decide⟩,⟨14184, by decide⟩,⟨14185, by decide⟩,⟨14186, by decide⟩,⟨14187, by decide⟩,⟨14188, by decide⟩,⟨14189, by decide⟩,⟨14190, by decide⟩,⟨14191, by decide⟩,⟨14192, by decide⟩,⟨14193, by decide⟩,⟨14194, by decide⟩,⟨14195, by decide⟩,⟨14196, by decide⟩,⟨14197, by decide⟩,⟨14198, by decide⟩]
def part6 : List (Fin 77381) := [⟨14199, by decide⟩,⟨14200, by decide⟩,⟨14201, by decide⟩,⟨14202, by decide⟩,⟨14203, by decide⟩,⟨14204, by decide⟩,⟨14205, by decide⟩,⟨14206, by decide⟩,⟨14207, by decide⟩,⟨14208, by decide⟩,⟨14209, by decide⟩,⟨14210, by decide⟩,⟨14211, by decide⟩,⟨14212, by decide⟩,⟨14213, by decide⟩,⟨14214, by decide⟩]
def part7 : List (Fin 77381) := [⟨14215, by decide⟩,⟨14216, by decide⟩,⟨14217, by decide⟩,⟨14218, by decide⟩,⟨14219, by decide⟩,⟨14220, by decide⟩,⟨14221, by decide⟩,⟨14222, by decide⟩,⟨14223, by decide⟩,⟨14224, by decide⟩,⟨14225, by decide⟩,⟨14226, by decide⟩,⟨14227, by decide⟩,⟨14228, by decide⟩,⟨14229, by decide⟩,⟨14230, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 14103 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 14103 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_14103
