import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_07087`: IDs 7087 … 7214

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 7087 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_07087
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨7087, by decide⟩,⟨7088, by decide⟩,⟨7089, by decide⟩,⟨7090, by decide⟩,⟨7091, by decide⟩,⟨7092, by decide⟩,⟨7093, by decide⟩,⟨7094, by decide⟩,⟨7095, by decide⟩,⟨7096, by decide⟩,⟨7097, by decide⟩,⟨7098, by decide⟩,⟨7099, by decide⟩,⟨7100, by decide⟩,⟨7101, by decide⟩,⟨7102, by decide⟩]
def part1 : List (Fin 77381) := [⟨7103, by decide⟩,⟨7104, by decide⟩,⟨7105, by decide⟩,⟨7106, by decide⟩,⟨7107, by decide⟩,⟨7108, by decide⟩,⟨7109, by decide⟩,⟨7110, by decide⟩,⟨7111, by decide⟩,⟨7112, by decide⟩,⟨7113, by decide⟩,⟨7114, by decide⟩,⟨7115, by decide⟩,⟨7116, by decide⟩,⟨7117, by decide⟩,⟨7118, by decide⟩]
def part2 : List (Fin 77381) := [⟨7119, by decide⟩,⟨7120, by decide⟩,⟨7121, by decide⟩,⟨7122, by decide⟩,⟨7123, by decide⟩,⟨7124, by decide⟩,⟨7125, by decide⟩,⟨7126, by decide⟩,⟨7127, by decide⟩,⟨7128, by decide⟩,⟨7129, by decide⟩,⟨7130, by decide⟩,⟨7131, by decide⟩,⟨7132, by decide⟩,⟨7133, by decide⟩,⟨7134, by decide⟩]
def part3 : List (Fin 77381) := [⟨7135, by decide⟩,⟨7136, by decide⟩,⟨7137, by decide⟩,⟨7138, by decide⟩,⟨7139, by decide⟩,⟨7140, by decide⟩,⟨7141, by decide⟩,⟨7142, by decide⟩,⟨7143, by decide⟩,⟨7144, by decide⟩,⟨7145, by decide⟩,⟨7146, by decide⟩,⟨7147, by decide⟩,⟨7148, by decide⟩,⟨7149, by decide⟩,⟨7150, by decide⟩]
def part4 : List (Fin 77381) := [⟨7151, by decide⟩,⟨7152, by decide⟩,⟨7153, by decide⟩,⟨7154, by decide⟩,⟨7155, by decide⟩,⟨7156, by decide⟩,⟨7157, by decide⟩,⟨7158, by decide⟩,⟨7159, by decide⟩,⟨7160, by decide⟩,⟨7161, by decide⟩,⟨7162, by decide⟩,⟨7163, by decide⟩,⟨7164, by decide⟩,⟨7165, by decide⟩,⟨7166, by decide⟩]
def part5 : List (Fin 77381) := [⟨7167, by decide⟩,⟨7168, by decide⟩,⟨7169, by decide⟩,⟨7170, by decide⟩,⟨7171, by decide⟩,⟨7172, by decide⟩,⟨7173, by decide⟩,⟨7174, by decide⟩,⟨7175, by decide⟩,⟨7176, by decide⟩,⟨7177, by decide⟩,⟨7178, by decide⟩,⟨7179, by decide⟩,⟨7180, by decide⟩,⟨7181, by decide⟩,⟨7182, by decide⟩]
def part6 : List (Fin 77381) := [⟨7183, by decide⟩,⟨7184, by decide⟩,⟨7185, by decide⟩,⟨7186, by decide⟩,⟨7187, by decide⟩,⟨7188, by decide⟩,⟨7189, by decide⟩,⟨7190, by decide⟩,⟨7191, by decide⟩,⟨7192, by decide⟩,⟨7193, by decide⟩,⟨7194, by decide⟩,⟨7195, by decide⟩,⟨7196, by decide⟩,⟨7197, by decide⟩,⟨7198, by decide⟩]
def part7 : List (Fin 77381) := [⟨7199, by decide⟩,⟨7200, by decide⟩,⟨7201, by decide⟩,⟨7202, by decide⟩,⟨7203, by decide⟩,⟨7204, by decide⟩,⟨7205, by decide⟩,⟨7206, by decide⟩,⟨7207, by decide⟩,⟨7208, by decide⟩,⟨7209, by decide⟩,⟨7210, by decide⟩,⟨7211, by decide⟩,⟨7212, by decide⟩,⟨7213, by decide⟩,⟨7214, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 7087 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 7087 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_07087
