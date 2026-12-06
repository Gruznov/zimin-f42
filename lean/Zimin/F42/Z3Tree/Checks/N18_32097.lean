import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_32097`: IDs 32097 … 32224

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 32097 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_32097
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨32097, by decide⟩,⟨32098, by decide⟩,⟨32099, by decide⟩,⟨32100, by decide⟩,⟨32101, by decide⟩,⟨32102, by decide⟩,⟨32103, by decide⟩,⟨32104, by decide⟩,⟨32105, by decide⟩,⟨32106, by decide⟩,⟨32107, by decide⟩,⟨32108, by decide⟩,⟨32109, by decide⟩,⟨32110, by decide⟩,⟨32111, by decide⟩,⟨32112, by decide⟩]
def part1 : List (Fin 77381) := [⟨32113, by decide⟩,⟨32114, by decide⟩,⟨32115, by decide⟩,⟨32116, by decide⟩,⟨32117, by decide⟩,⟨32118, by decide⟩,⟨32119, by decide⟩,⟨32120, by decide⟩,⟨32121, by decide⟩,⟨32122, by decide⟩,⟨32123, by decide⟩,⟨32124, by decide⟩,⟨32125, by decide⟩,⟨32126, by decide⟩,⟨32127, by decide⟩,⟨32128, by decide⟩]
def part2 : List (Fin 77381) := [⟨32129, by decide⟩,⟨32130, by decide⟩,⟨32131, by decide⟩,⟨32132, by decide⟩,⟨32133, by decide⟩,⟨32134, by decide⟩,⟨32135, by decide⟩,⟨32136, by decide⟩,⟨32137, by decide⟩,⟨32138, by decide⟩,⟨32139, by decide⟩,⟨32140, by decide⟩,⟨32141, by decide⟩,⟨32142, by decide⟩,⟨32143, by decide⟩,⟨32144, by decide⟩]
def part3 : List (Fin 77381) := [⟨32145, by decide⟩,⟨32146, by decide⟩,⟨32147, by decide⟩,⟨32148, by decide⟩,⟨32149, by decide⟩,⟨32150, by decide⟩,⟨32151, by decide⟩,⟨32152, by decide⟩,⟨32153, by decide⟩,⟨32154, by decide⟩,⟨32155, by decide⟩,⟨32156, by decide⟩,⟨32157, by decide⟩,⟨32158, by decide⟩,⟨32159, by decide⟩,⟨32160, by decide⟩]
def part4 : List (Fin 77381) := [⟨32161, by decide⟩,⟨32162, by decide⟩,⟨32163, by decide⟩,⟨32164, by decide⟩,⟨32165, by decide⟩,⟨32166, by decide⟩,⟨32167, by decide⟩,⟨32168, by decide⟩,⟨32169, by decide⟩,⟨32170, by decide⟩,⟨32171, by decide⟩,⟨32172, by decide⟩,⟨32173, by decide⟩,⟨32174, by decide⟩,⟨32175, by decide⟩,⟨32176, by decide⟩]
def part5 : List (Fin 77381) := [⟨32177, by decide⟩,⟨32178, by decide⟩,⟨32179, by decide⟩,⟨32180, by decide⟩,⟨32181, by decide⟩,⟨32182, by decide⟩,⟨32183, by decide⟩,⟨32184, by decide⟩,⟨32185, by decide⟩,⟨32186, by decide⟩,⟨32187, by decide⟩,⟨32188, by decide⟩,⟨32189, by decide⟩,⟨32190, by decide⟩,⟨32191, by decide⟩,⟨32192, by decide⟩]
def part6 : List (Fin 77381) := [⟨32193, by decide⟩,⟨32194, by decide⟩,⟨32195, by decide⟩,⟨32196, by decide⟩,⟨32197, by decide⟩,⟨32198, by decide⟩,⟨32199, by decide⟩,⟨32200, by decide⟩,⟨32201, by decide⟩,⟨32202, by decide⟩,⟨32203, by decide⟩,⟨32204, by decide⟩,⟨32205, by decide⟩,⟨32206, by decide⟩,⟨32207, by decide⟩,⟨32208, by decide⟩]
def part7 : List (Fin 77381) := [⟨32209, by decide⟩,⟨32210, by decide⟩,⟨32211, by decide⟩,⟨32212, by decide⟩,⟨32213, by decide⟩,⟨32214, by decide⟩,⟨32215, by decide⟩,⟨32216, by decide⟩,⟨32217, by decide⟩,⟨32218, by decide⟩,⟨32219, by decide⟩,⟨32220, by decide⟩,⟨32221, by decide⟩,⟨32222, by decide⟩,⟨32223, by decide⟩,⟨32224, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 32097 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 32097 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_32097
