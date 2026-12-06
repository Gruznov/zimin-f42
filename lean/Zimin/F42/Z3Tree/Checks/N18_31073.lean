import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_31073`: IDs 31073 … 31200

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 31073 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_31073
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨31073, by decide⟩,⟨31074, by decide⟩,⟨31075, by decide⟩,⟨31076, by decide⟩,⟨31077, by decide⟩,⟨31078, by decide⟩,⟨31079, by decide⟩,⟨31080, by decide⟩,⟨31081, by decide⟩,⟨31082, by decide⟩,⟨31083, by decide⟩,⟨31084, by decide⟩,⟨31085, by decide⟩,⟨31086, by decide⟩,⟨31087, by decide⟩,⟨31088, by decide⟩]
def part1 : List (Fin 77381) := [⟨31089, by decide⟩,⟨31090, by decide⟩,⟨31091, by decide⟩,⟨31092, by decide⟩,⟨31093, by decide⟩,⟨31094, by decide⟩,⟨31095, by decide⟩,⟨31096, by decide⟩,⟨31097, by decide⟩,⟨31098, by decide⟩,⟨31099, by decide⟩,⟨31100, by decide⟩,⟨31101, by decide⟩,⟨31102, by decide⟩,⟨31103, by decide⟩,⟨31104, by decide⟩]
def part2 : List (Fin 77381) := [⟨31105, by decide⟩,⟨31106, by decide⟩,⟨31107, by decide⟩,⟨31108, by decide⟩,⟨31109, by decide⟩,⟨31110, by decide⟩,⟨31111, by decide⟩,⟨31112, by decide⟩,⟨31113, by decide⟩,⟨31114, by decide⟩,⟨31115, by decide⟩,⟨31116, by decide⟩,⟨31117, by decide⟩,⟨31118, by decide⟩,⟨31119, by decide⟩,⟨31120, by decide⟩]
def part3 : List (Fin 77381) := [⟨31121, by decide⟩,⟨31122, by decide⟩,⟨31123, by decide⟩,⟨31124, by decide⟩,⟨31125, by decide⟩,⟨31126, by decide⟩,⟨31127, by decide⟩,⟨31128, by decide⟩,⟨31129, by decide⟩,⟨31130, by decide⟩,⟨31131, by decide⟩,⟨31132, by decide⟩,⟨31133, by decide⟩,⟨31134, by decide⟩,⟨31135, by decide⟩,⟨31136, by decide⟩]
def part4 : List (Fin 77381) := [⟨31137, by decide⟩,⟨31138, by decide⟩,⟨31139, by decide⟩,⟨31140, by decide⟩,⟨31141, by decide⟩,⟨31142, by decide⟩,⟨31143, by decide⟩,⟨31144, by decide⟩,⟨31145, by decide⟩,⟨31146, by decide⟩,⟨31147, by decide⟩,⟨31148, by decide⟩,⟨31149, by decide⟩,⟨31150, by decide⟩,⟨31151, by decide⟩,⟨31152, by decide⟩]
def part5 : List (Fin 77381) := [⟨31153, by decide⟩,⟨31154, by decide⟩,⟨31155, by decide⟩,⟨31156, by decide⟩,⟨31157, by decide⟩,⟨31158, by decide⟩,⟨31159, by decide⟩,⟨31160, by decide⟩,⟨31161, by decide⟩,⟨31162, by decide⟩,⟨31163, by decide⟩,⟨31164, by decide⟩,⟨31165, by decide⟩,⟨31166, by decide⟩,⟨31167, by decide⟩,⟨31168, by decide⟩]
def part6 : List (Fin 77381) := [⟨31169, by decide⟩,⟨31170, by decide⟩,⟨31171, by decide⟩,⟨31172, by decide⟩,⟨31173, by decide⟩,⟨31174, by decide⟩,⟨31175, by decide⟩,⟨31176, by decide⟩,⟨31177, by decide⟩,⟨31178, by decide⟩,⟨31179, by decide⟩,⟨31180, by decide⟩,⟨31181, by decide⟩,⟨31182, by decide⟩,⟨31183, by decide⟩,⟨31184, by decide⟩]
def part7 : List (Fin 77381) := [⟨31185, by decide⟩,⟨31186, by decide⟩,⟨31187, by decide⟩,⟨31188, by decide⟩,⟨31189, by decide⟩,⟨31190, by decide⟩,⟨31191, by decide⟩,⟨31192, by decide⟩,⟨31193, by decide⟩,⟨31194, by decide⟩,⟨31195, by decide⟩,⟨31196, by decide⟩,⟨31197, by decide⟩,⟨31198, by decide⟩,⟨31199, by decide⟩,⟨31200, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 31073 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 31073 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_31073
