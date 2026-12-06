import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_21131`: IDs 21131 … 21258

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 21131 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_21131
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨21131, by decide⟩,⟨21132, by decide⟩,⟨21133, by decide⟩,⟨21134, by decide⟩,⟨21135, by decide⟩,⟨21136, by decide⟩,⟨21137, by decide⟩,⟨21138, by decide⟩,⟨21139, by decide⟩,⟨21140, by decide⟩,⟨21141, by decide⟩,⟨21142, by decide⟩,⟨21143, by decide⟩,⟨21144, by decide⟩,⟨21145, by decide⟩,⟨21146, by decide⟩]
def part1 : List (Fin 77381) := [⟨21147, by decide⟩,⟨21148, by decide⟩,⟨21149, by decide⟩,⟨21150, by decide⟩,⟨21151, by decide⟩,⟨21152, by decide⟩,⟨21153, by decide⟩,⟨21154, by decide⟩,⟨21155, by decide⟩,⟨21156, by decide⟩,⟨21157, by decide⟩,⟨21158, by decide⟩,⟨21159, by decide⟩,⟨21160, by decide⟩,⟨21161, by decide⟩,⟨21162, by decide⟩]
def part2 : List (Fin 77381) := [⟨21163, by decide⟩,⟨21164, by decide⟩,⟨21165, by decide⟩,⟨21166, by decide⟩,⟨21167, by decide⟩,⟨21168, by decide⟩,⟨21169, by decide⟩,⟨21170, by decide⟩,⟨21171, by decide⟩,⟨21172, by decide⟩,⟨21173, by decide⟩,⟨21174, by decide⟩,⟨21175, by decide⟩,⟨21176, by decide⟩,⟨21177, by decide⟩,⟨21178, by decide⟩]
def part3 : List (Fin 77381) := [⟨21179, by decide⟩,⟨21180, by decide⟩,⟨21181, by decide⟩,⟨21182, by decide⟩,⟨21183, by decide⟩,⟨21184, by decide⟩,⟨21185, by decide⟩,⟨21186, by decide⟩,⟨21187, by decide⟩,⟨21188, by decide⟩,⟨21189, by decide⟩,⟨21190, by decide⟩,⟨21191, by decide⟩,⟨21192, by decide⟩,⟨21193, by decide⟩,⟨21194, by decide⟩]
def part4 : List (Fin 77381) := [⟨21195, by decide⟩,⟨21196, by decide⟩,⟨21197, by decide⟩,⟨21198, by decide⟩,⟨21199, by decide⟩,⟨21200, by decide⟩,⟨21201, by decide⟩,⟨21202, by decide⟩,⟨21203, by decide⟩,⟨21204, by decide⟩,⟨21205, by decide⟩,⟨21206, by decide⟩,⟨21207, by decide⟩,⟨21208, by decide⟩,⟨21209, by decide⟩,⟨21210, by decide⟩]
def part5 : List (Fin 77381) := [⟨21211, by decide⟩,⟨21212, by decide⟩,⟨21213, by decide⟩,⟨21214, by decide⟩,⟨21215, by decide⟩,⟨21216, by decide⟩,⟨21217, by decide⟩,⟨21218, by decide⟩,⟨21219, by decide⟩,⟨21220, by decide⟩,⟨21221, by decide⟩,⟨21222, by decide⟩,⟨21223, by decide⟩,⟨21224, by decide⟩,⟨21225, by decide⟩,⟨21226, by decide⟩]
def part6 : List (Fin 77381) := [⟨21227, by decide⟩,⟨21228, by decide⟩,⟨21229, by decide⟩,⟨21230, by decide⟩,⟨21231, by decide⟩,⟨21232, by decide⟩,⟨21233, by decide⟩,⟨21234, by decide⟩,⟨21235, by decide⟩,⟨21236, by decide⟩,⟨21237, by decide⟩,⟨21238, by decide⟩,⟨21239, by decide⟩,⟨21240, by decide⟩,⟨21241, by decide⟩,⟨21242, by decide⟩]
def part7 : List (Fin 77381) := [⟨21243, by decide⟩,⟨21244, by decide⟩,⟨21245, by decide⟩,⟨21246, by decide⟩,⟨21247, by decide⟩,⟨21248, by decide⟩,⟨21249, by decide⟩,⟨21250, by decide⟩,⟨21251, by decide⟩,⟨21252, by decide⟩,⟨21253, by decide⟩,⟨21254, by decide⟩,⟨21255, by decide⟩,⟨21256, by decide⟩,⟨21257, by decide⟩,⟨21258, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 21131 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 21131 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_21131
