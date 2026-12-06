import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_08111`: IDs 8111 … 8238

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 8111 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_08111
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨8111, by decide⟩,⟨8112, by decide⟩,⟨8113, by decide⟩,⟨8114, by decide⟩,⟨8115, by decide⟩,⟨8116, by decide⟩,⟨8117, by decide⟩,⟨8118, by decide⟩,⟨8119, by decide⟩,⟨8120, by decide⟩,⟨8121, by decide⟩,⟨8122, by decide⟩,⟨8123, by decide⟩,⟨8124, by decide⟩,⟨8125, by decide⟩,⟨8126, by decide⟩]
def part1 : List (Fin 77381) := [⟨8127, by decide⟩,⟨8128, by decide⟩,⟨8129, by decide⟩,⟨8130, by decide⟩,⟨8131, by decide⟩,⟨8132, by decide⟩,⟨8133, by decide⟩,⟨8134, by decide⟩,⟨8135, by decide⟩,⟨8136, by decide⟩,⟨8137, by decide⟩,⟨8138, by decide⟩,⟨8139, by decide⟩,⟨8140, by decide⟩,⟨8141, by decide⟩,⟨8142, by decide⟩]
def part2 : List (Fin 77381) := [⟨8143, by decide⟩,⟨8144, by decide⟩,⟨8145, by decide⟩,⟨8146, by decide⟩,⟨8147, by decide⟩,⟨8148, by decide⟩,⟨8149, by decide⟩,⟨8150, by decide⟩,⟨8151, by decide⟩,⟨8152, by decide⟩,⟨8153, by decide⟩,⟨8154, by decide⟩,⟨8155, by decide⟩,⟨8156, by decide⟩,⟨8157, by decide⟩,⟨8158, by decide⟩]
def part3 : List (Fin 77381) := [⟨8159, by decide⟩,⟨8160, by decide⟩,⟨8161, by decide⟩,⟨8162, by decide⟩,⟨8163, by decide⟩,⟨8164, by decide⟩,⟨8165, by decide⟩,⟨8166, by decide⟩,⟨8167, by decide⟩,⟨8168, by decide⟩,⟨8169, by decide⟩,⟨8170, by decide⟩,⟨8171, by decide⟩,⟨8172, by decide⟩,⟨8173, by decide⟩,⟨8174, by decide⟩]
def part4 : List (Fin 77381) := [⟨8175, by decide⟩,⟨8176, by decide⟩,⟨8177, by decide⟩,⟨8178, by decide⟩,⟨8179, by decide⟩,⟨8180, by decide⟩,⟨8181, by decide⟩,⟨8182, by decide⟩,⟨8183, by decide⟩,⟨8184, by decide⟩,⟨8185, by decide⟩,⟨8186, by decide⟩,⟨8187, by decide⟩,⟨8188, by decide⟩,⟨8189, by decide⟩,⟨8190, by decide⟩]
def part5 : List (Fin 77381) := [⟨8191, by decide⟩,⟨8192, by decide⟩,⟨8193, by decide⟩,⟨8194, by decide⟩,⟨8195, by decide⟩,⟨8196, by decide⟩,⟨8197, by decide⟩,⟨8198, by decide⟩,⟨8199, by decide⟩,⟨8200, by decide⟩,⟨8201, by decide⟩,⟨8202, by decide⟩,⟨8203, by decide⟩,⟨8204, by decide⟩,⟨8205, by decide⟩,⟨8206, by decide⟩]
def part6 : List (Fin 77381) := [⟨8207, by decide⟩,⟨8208, by decide⟩,⟨8209, by decide⟩,⟨8210, by decide⟩,⟨8211, by decide⟩,⟨8212, by decide⟩,⟨8213, by decide⟩,⟨8214, by decide⟩,⟨8215, by decide⟩,⟨8216, by decide⟩,⟨8217, by decide⟩,⟨8218, by decide⟩,⟨8219, by decide⟩,⟨8220, by decide⟩,⟨8221, by decide⟩,⟨8222, by decide⟩]
def part7 : List (Fin 77381) := [⟨8223, by decide⟩,⟨8224, by decide⟩,⟨8225, by decide⟩,⟨8226, by decide⟩,⟨8227, by decide⟩,⟨8228, by decide⟩,⟨8229, by decide⟩,⟨8230, by decide⟩,⟨8231, by decide⟩,⟨8232, by decide⟩,⟨8233, by decide⟩,⟨8234, by decide⟩,⟨8235, by decide⟩,⟨8236, by decide⟩,⟨8237, by decide⟩,⟨8238, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 8111 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 8111 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_08111
