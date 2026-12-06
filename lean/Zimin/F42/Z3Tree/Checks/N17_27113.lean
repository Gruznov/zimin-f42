import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_27113`: IDs 27113 … 27240

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 27113 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_27113
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨27113, by decide⟩,⟨27114, by decide⟩,⟨27115, by decide⟩,⟨27116, by decide⟩,⟨27117, by decide⟩,⟨27118, by decide⟩,⟨27119, by decide⟩,⟨27120, by decide⟩,⟨27121, by decide⟩,⟨27122, by decide⟩,⟨27123, by decide⟩,⟨27124, by decide⟩,⟨27125, by decide⟩,⟨27126, by decide⟩,⟨27127, by decide⟩,⟨27128, by decide⟩]
def part1 : List (Fin 77381) := [⟨27129, by decide⟩,⟨27130, by decide⟩,⟨27131, by decide⟩,⟨27132, by decide⟩,⟨27133, by decide⟩,⟨27134, by decide⟩,⟨27135, by decide⟩,⟨27136, by decide⟩,⟨27137, by decide⟩,⟨27138, by decide⟩,⟨27139, by decide⟩,⟨27140, by decide⟩,⟨27141, by decide⟩,⟨27142, by decide⟩,⟨27143, by decide⟩,⟨27144, by decide⟩]
def part2 : List (Fin 77381) := [⟨27145, by decide⟩,⟨27146, by decide⟩,⟨27147, by decide⟩,⟨27148, by decide⟩,⟨27149, by decide⟩,⟨27150, by decide⟩,⟨27151, by decide⟩,⟨27152, by decide⟩,⟨27153, by decide⟩,⟨27154, by decide⟩,⟨27155, by decide⟩,⟨27156, by decide⟩,⟨27157, by decide⟩,⟨27158, by decide⟩,⟨27159, by decide⟩,⟨27160, by decide⟩]
def part3 : List (Fin 77381) := [⟨27161, by decide⟩,⟨27162, by decide⟩,⟨27163, by decide⟩,⟨27164, by decide⟩,⟨27165, by decide⟩,⟨27166, by decide⟩,⟨27167, by decide⟩,⟨27168, by decide⟩,⟨27169, by decide⟩,⟨27170, by decide⟩,⟨27171, by decide⟩,⟨27172, by decide⟩,⟨27173, by decide⟩,⟨27174, by decide⟩,⟨27175, by decide⟩,⟨27176, by decide⟩]
def part4 : List (Fin 77381) := [⟨27177, by decide⟩,⟨27178, by decide⟩,⟨27179, by decide⟩,⟨27180, by decide⟩,⟨27181, by decide⟩,⟨27182, by decide⟩,⟨27183, by decide⟩,⟨27184, by decide⟩,⟨27185, by decide⟩,⟨27186, by decide⟩,⟨27187, by decide⟩,⟨27188, by decide⟩,⟨27189, by decide⟩,⟨27190, by decide⟩,⟨27191, by decide⟩,⟨27192, by decide⟩]
def part5 : List (Fin 77381) := [⟨27193, by decide⟩,⟨27194, by decide⟩,⟨27195, by decide⟩,⟨27196, by decide⟩,⟨27197, by decide⟩,⟨27198, by decide⟩,⟨27199, by decide⟩,⟨27200, by decide⟩,⟨27201, by decide⟩,⟨27202, by decide⟩,⟨27203, by decide⟩,⟨27204, by decide⟩,⟨27205, by decide⟩,⟨27206, by decide⟩,⟨27207, by decide⟩,⟨27208, by decide⟩]
def part6 : List (Fin 77381) := [⟨27209, by decide⟩,⟨27210, by decide⟩,⟨27211, by decide⟩,⟨27212, by decide⟩,⟨27213, by decide⟩,⟨27214, by decide⟩,⟨27215, by decide⟩,⟨27216, by decide⟩,⟨27217, by decide⟩,⟨27218, by decide⟩,⟨27219, by decide⟩,⟨27220, by decide⟩,⟨27221, by decide⟩,⟨27222, by decide⟩,⟨27223, by decide⟩,⟨27224, by decide⟩]
def part7 : List (Fin 77381) := [⟨27225, by decide⟩,⟨27226, by decide⟩,⟨27227, by decide⟩,⟨27228, by decide⟩,⟨27229, by decide⟩,⟨27230, by decide⟩,⟨27231, by decide⟩,⟨27232, by decide⟩,⟨27233, by decide⟩,⟨27234, by decide⟩,⟨27235, by decide⟩,⟨27236, by decide⟩,⟨27237, by decide⟩,⟨27238, by decide⟩,⟨27239, by decide⟩,⟨27240, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 27113 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 27113 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_27113
