import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P00H1`: IDs 128 … 255

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 0 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P00H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨128, by decide⟩,⟨129, by decide⟩,⟨130, by decide⟩,⟨131, by decide⟩,⟨132, by decide⟩,⟨133, by decide⟩,⟨134, by decide⟩,⟨135, by decide⟩,⟨136, by decide⟩,⟨137, by decide⟩,⟨138, by decide⟩,⟨139, by decide⟩,⟨140, by decide⟩,⟨141, by decide⟩,⟨142, by decide⟩,⟨143, by decide⟩]
def part1 : List (Fin 77381) := [⟨144, by decide⟩,⟨145, by decide⟩,⟨146, by decide⟩,⟨147, by decide⟩,⟨148, by decide⟩,⟨149, by decide⟩,⟨150, by decide⟩,⟨151, by decide⟩,⟨152, by decide⟩,⟨153, by decide⟩,⟨154, by decide⟩,⟨155, by decide⟩,⟨156, by decide⟩,⟨157, by decide⟩,⟨158, by decide⟩,⟨159, by decide⟩]
def part2 : List (Fin 77381) := [⟨160, by decide⟩,⟨161, by decide⟩,⟨162, by decide⟩,⟨163, by decide⟩,⟨164, by decide⟩,⟨165, by decide⟩,⟨166, by decide⟩,⟨167, by decide⟩,⟨168, by decide⟩,⟨169, by decide⟩,⟨170, by decide⟩,⟨171, by decide⟩,⟨172, by decide⟩,⟨173, by decide⟩,⟨174, by decide⟩,⟨175, by decide⟩]
def part3 : List (Fin 77381) := [⟨176, by decide⟩,⟨177, by decide⟩,⟨178, by decide⟩,⟨179, by decide⟩,⟨180, by decide⟩,⟨181, by decide⟩,⟨182, by decide⟩,⟨183, by decide⟩,⟨184, by decide⟩,⟨185, by decide⟩,⟨186, by decide⟩,⟨187, by decide⟩,⟨188, by decide⟩,⟨189, by decide⟩,⟨190, by decide⟩,⟨191, by decide⟩]
def part4 : List (Fin 77381) := [⟨192, by decide⟩,⟨193, by decide⟩,⟨194, by decide⟩,⟨195, by decide⟩,⟨196, by decide⟩,⟨197, by decide⟩,⟨198, by decide⟩,⟨199, by decide⟩,⟨200, by decide⟩,⟨201, by decide⟩,⟨202, by decide⟩,⟨203, by decide⟩,⟨204, by decide⟩,⟨205, by decide⟩,⟨206, by decide⟩,⟨207, by decide⟩]
def part5 : List (Fin 77381) := [⟨208, by decide⟩,⟨209, by decide⟩,⟨210, by decide⟩,⟨211, by decide⟩,⟨212, by decide⟩,⟨213, by decide⟩,⟨214, by decide⟩,⟨215, by decide⟩,⟨216, by decide⟩,⟨217, by decide⟩,⟨218, by decide⟩,⟨219, by decide⟩,⟨220, by decide⟩,⟨221, by decide⟩,⟨222, by decide⟩,⟨223, by decide⟩]
def part6 : List (Fin 77381) := [⟨224, by decide⟩,⟨225, by decide⟩,⟨226, by decide⟩,⟨227, by decide⟩,⟨228, by decide⟩,⟨229, by decide⟩,⟨230, by decide⟩,⟨231, by decide⟩,⟨232, by decide⟩,⟨233, by decide⟩,⟨234, by decide⟩,⟨235, by decide⟩,⟨236, by decide⟩,⟨237, by decide⟩,⟨238, by decide⟩,⟨239, by decide⟩]
def part7 : List (Fin 77381) := [⟨240, by decide⟩,⟨241, by decide⟩,⟨242, by decide⟩,⟨243, by decide⟩,⟨244, by decide⟩,⟨245, by decide⟩,⟨246, by decide⟩,⟨247, by decide⟩,⟨248, by decide⟩,⟨249, by decide⟩,⟨250, by decide⟩,⟨251, by decide⟩,⟨252, by decide⟩,⟨253, by decide⟩,⟨254, by decide⟩,⟨255, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨0, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P00H1
