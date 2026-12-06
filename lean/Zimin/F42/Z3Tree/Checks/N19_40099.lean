import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_40099`: IDs 40099 … 40226

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 40099 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_40099
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨40099, by decide⟩,⟨40100, by decide⟩,⟨40101, by decide⟩,⟨40102, by decide⟩,⟨40103, by decide⟩,⟨40104, by decide⟩,⟨40105, by decide⟩,⟨40106, by decide⟩,⟨40107, by decide⟩,⟨40108, by decide⟩,⟨40109, by decide⟩,⟨40110, by decide⟩,⟨40111, by decide⟩,⟨40112, by decide⟩,⟨40113, by decide⟩,⟨40114, by decide⟩]
def part1 : List (Fin 77381) := [⟨40115, by decide⟩,⟨40116, by decide⟩,⟨40117, by decide⟩,⟨40118, by decide⟩,⟨40119, by decide⟩,⟨40120, by decide⟩,⟨40121, by decide⟩,⟨40122, by decide⟩,⟨40123, by decide⟩,⟨40124, by decide⟩,⟨40125, by decide⟩,⟨40126, by decide⟩,⟨40127, by decide⟩,⟨40128, by decide⟩,⟨40129, by decide⟩,⟨40130, by decide⟩]
def part2 : List (Fin 77381) := [⟨40131, by decide⟩,⟨40132, by decide⟩,⟨40133, by decide⟩,⟨40134, by decide⟩,⟨40135, by decide⟩,⟨40136, by decide⟩,⟨40137, by decide⟩,⟨40138, by decide⟩,⟨40139, by decide⟩,⟨40140, by decide⟩,⟨40141, by decide⟩,⟨40142, by decide⟩,⟨40143, by decide⟩,⟨40144, by decide⟩,⟨40145, by decide⟩,⟨40146, by decide⟩]
def part3 : List (Fin 77381) := [⟨40147, by decide⟩,⟨40148, by decide⟩,⟨40149, by decide⟩,⟨40150, by decide⟩,⟨40151, by decide⟩,⟨40152, by decide⟩,⟨40153, by decide⟩,⟨40154, by decide⟩,⟨40155, by decide⟩,⟨40156, by decide⟩,⟨40157, by decide⟩,⟨40158, by decide⟩,⟨40159, by decide⟩,⟨40160, by decide⟩,⟨40161, by decide⟩,⟨40162, by decide⟩]
def part4 : List (Fin 77381) := [⟨40163, by decide⟩,⟨40164, by decide⟩,⟨40165, by decide⟩,⟨40166, by decide⟩,⟨40167, by decide⟩,⟨40168, by decide⟩,⟨40169, by decide⟩,⟨40170, by decide⟩,⟨40171, by decide⟩,⟨40172, by decide⟩,⟨40173, by decide⟩,⟨40174, by decide⟩,⟨40175, by decide⟩,⟨40176, by decide⟩,⟨40177, by decide⟩,⟨40178, by decide⟩]
def part5 : List (Fin 77381) := [⟨40179, by decide⟩,⟨40180, by decide⟩,⟨40181, by decide⟩,⟨40182, by decide⟩,⟨40183, by decide⟩,⟨40184, by decide⟩,⟨40185, by decide⟩,⟨40186, by decide⟩,⟨40187, by decide⟩,⟨40188, by decide⟩,⟨40189, by decide⟩,⟨40190, by decide⟩,⟨40191, by decide⟩,⟨40192, by decide⟩,⟨40193, by decide⟩,⟨40194, by decide⟩]
def part6 : List (Fin 77381) := [⟨40195, by decide⟩,⟨40196, by decide⟩,⟨40197, by decide⟩,⟨40198, by decide⟩,⟨40199, by decide⟩,⟨40200, by decide⟩,⟨40201, by decide⟩,⟨40202, by decide⟩,⟨40203, by decide⟩,⟨40204, by decide⟩,⟨40205, by decide⟩,⟨40206, by decide⟩,⟨40207, by decide⟩,⟨40208, by decide⟩,⟨40209, by decide⟩,⟨40210, by decide⟩]
def part7 : List (Fin 77381) := [⟨40211, by decide⟩,⟨40212, by decide⟩,⟨40213, by decide⟩,⟨40214, by decide⟩,⟨40215, by decide⟩,⟨40216, by decide⟩,⟨40217, by decide⟩,⟨40218, by decide⟩,⟨40219, by decide⟩,⟨40220, by decide⟩,⟨40221, by decide⟩,⟨40222, by decide⟩,⟨40223, by decide⟩,⟨40224, by decide⟩,⟨40225, by decide⟩,⟨40226, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 40099 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 40099 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_40099
