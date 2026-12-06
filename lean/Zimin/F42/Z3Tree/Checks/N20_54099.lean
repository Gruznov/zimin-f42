import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_54099`: IDs 54099 … 54226

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 54099 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_54099
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨54099, by decide⟩,⟨54100, by decide⟩,⟨54101, by decide⟩,⟨54102, by decide⟩,⟨54103, by decide⟩,⟨54104, by decide⟩,⟨54105, by decide⟩,⟨54106, by decide⟩,⟨54107, by decide⟩,⟨54108, by decide⟩,⟨54109, by decide⟩,⟨54110, by decide⟩,⟨54111, by decide⟩,⟨54112, by decide⟩,⟨54113, by decide⟩,⟨54114, by decide⟩]
def part1 : List (Fin 77381) := [⟨54115, by decide⟩,⟨54116, by decide⟩,⟨54117, by decide⟩,⟨54118, by decide⟩,⟨54119, by decide⟩,⟨54120, by decide⟩,⟨54121, by decide⟩,⟨54122, by decide⟩,⟨54123, by decide⟩,⟨54124, by decide⟩,⟨54125, by decide⟩,⟨54126, by decide⟩,⟨54127, by decide⟩,⟨54128, by decide⟩,⟨54129, by decide⟩,⟨54130, by decide⟩]
def part2 : List (Fin 77381) := [⟨54131, by decide⟩,⟨54132, by decide⟩,⟨54133, by decide⟩,⟨54134, by decide⟩,⟨54135, by decide⟩,⟨54136, by decide⟩,⟨54137, by decide⟩,⟨54138, by decide⟩,⟨54139, by decide⟩,⟨54140, by decide⟩,⟨54141, by decide⟩,⟨54142, by decide⟩,⟨54143, by decide⟩,⟨54144, by decide⟩,⟨54145, by decide⟩,⟨54146, by decide⟩]
def part3 : List (Fin 77381) := [⟨54147, by decide⟩,⟨54148, by decide⟩,⟨54149, by decide⟩,⟨54150, by decide⟩,⟨54151, by decide⟩,⟨54152, by decide⟩,⟨54153, by decide⟩,⟨54154, by decide⟩,⟨54155, by decide⟩,⟨54156, by decide⟩,⟨54157, by decide⟩,⟨54158, by decide⟩,⟨54159, by decide⟩,⟨54160, by decide⟩,⟨54161, by decide⟩,⟨54162, by decide⟩]
def part4 : List (Fin 77381) := [⟨54163, by decide⟩,⟨54164, by decide⟩,⟨54165, by decide⟩,⟨54166, by decide⟩,⟨54167, by decide⟩,⟨54168, by decide⟩,⟨54169, by decide⟩,⟨54170, by decide⟩,⟨54171, by decide⟩,⟨54172, by decide⟩,⟨54173, by decide⟩,⟨54174, by decide⟩,⟨54175, by decide⟩,⟨54176, by decide⟩,⟨54177, by decide⟩,⟨54178, by decide⟩]
def part5 : List (Fin 77381) := [⟨54179, by decide⟩,⟨54180, by decide⟩,⟨54181, by decide⟩,⟨54182, by decide⟩,⟨54183, by decide⟩,⟨54184, by decide⟩,⟨54185, by decide⟩,⟨54186, by decide⟩,⟨54187, by decide⟩,⟨54188, by decide⟩,⟨54189, by decide⟩,⟨54190, by decide⟩,⟨54191, by decide⟩,⟨54192, by decide⟩,⟨54193, by decide⟩,⟨54194, by decide⟩]
def part6 : List (Fin 77381) := [⟨54195, by decide⟩,⟨54196, by decide⟩,⟨54197, by decide⟩,⟨54198, by decide⟩,⟨54199, by decide⟩,⟨54200, by decide⟩,⟨54201, by decide⟩,⟨54202, by decide⟩,⟨54203, by decide⟩,⟨54204, by decide⟩,⟨54205, by decide⟩,⟨54206, by decide⟩,⟨54207, by decide⟩,⟨54208, by decide⟩,⟨54209, by decide⟩,⟨54210, by decide⟩]
def part7 : List (Fin 77381) := [⟨54211, by decide⟩,⟨54212, by decide⟩,⟨54213, by decide⟩,⟨54214, by decide⟩,⟨54215, by decide⟩,⟨54216, by decide⟩,⟨54217, by decide⟩,⟨54218, by decide⟩,⟨54219, by decide⟩,⟨54220, by decide⟩,⟨54221, by decide⟩,⟨54222, by decide⟩,⟨54223, by decide⟩,⟨54224, by decide⟩,⟨54225, by decide⟩,⟨54226, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 54099 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 54099 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_54099
