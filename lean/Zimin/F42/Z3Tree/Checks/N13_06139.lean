import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_06139`: IDs 6139 … 6266

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 6139 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_06139
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨6139, by decide⟩,⟨6140, by decide⟩,⟨6141, by decide⟩,⟨6142, by decide⟩,⟨6143, by decide⟩,⟨6144, by decide⟩,⟨6145, by decide⟩,⟨6146, by decide⟩,⟨6147, by decide⟩,⟨6148, by decide⟩,⟨6149, by decide⟩,⟨6150, by decide⟩,⟨6151, by decide⟩,⟨6152, by decide⟩,⟨6153, by decide⟩,⟨6154, by decide⟩]
def part1 : List (Fin 77381) := [⟨6155, by decide⟩,⟨6156, by decide⟩,⟨6157, by decide⟩,⟨6158, by decide⟩,⟨6159, by decide⟩,⟨6160, by decide⟩,⟨6161, by decide⟩,⟨6162, by decide⟩,⟨6163, by decide⟩,⟨6164, by decide⟩,⟨6165, by decide⟩,⟨6166, by decide⟩,⟨6167, by decide⟩,⟨6168, by decide⟩,⟨6169, by decide⟩,⟨6170, by decide⟩]
def part2 : List (Fin 77381) := [⟨6171, by decide⟩,⟨6172, by decide⟩,⟨6173, by decide⟩,⟨6174, by decide⟩,⟨6175, by decide⟩,⟨6176, by decide⟩,⟨6177, by decide⟩,⟨6178, by decide⟩,⟨6179, by decide⟩,⟨6180, by decide⟩,⟨6181, by decide⟩,⟨6182, by decide⟩,⟨6183, by decide⟩,⟨6184, by decide⟩,⟨6185, by decide⟩,⟨6186, by decide⟩]
def part3 : List (Fin 77381) := [⟨6187, by decide⟩,⟨6188, by decide⟩,⟨6189, by decide⟩,⟨6190, by decide⟩,⟨6191, by decide⟩,⟨6192, by decide⟩,⟨6193, by decide⟩,⟨6194, by decide⟩,⟨6195, by decide⟩,⟨6196, by decide⟩,⟨6197, by decide⟩,⟨6198, by decide⟩,⟨6199, by decide⟩,⟨6200, by decide⟩,⟨6201, by decide⟩,⟨6202, by decide⟩]
def part4 : List (Fin 77381) := [⟨6203, by decide⟩,⟨6204, by decide⟩,⟨6205, by decide⟩,⟨6206, by decide⟩,⟨6207, by decide⟩,⟨6208, by decide⟩,⟨6209, by decide⟩,⟨6210, by decide⟩,⟨6211, by decide⟩,⟨6212, by decide⟩,⟨6213, by decide⟩,⟨6214, by decide⟩,⟨6215, by decide⟩,⟨6216, by decide⟩,⟨6217, by decide⟩,⟨6218, by decide⟩]
def part5 : List (Fin 77381) := [⟨6219, by decide⟩,⟨6220, by decide⟩,⟨6221, by decide⟩,⟨6222, by decide⟩,⟨6223, by decide⟩,⟨6224, by decide⟩,⟨6225, by decide⟩,⟨6226, by decide⟩,⟨6227, by decide⟩,⟨6228, by decide⟩,⟨6229, by decide⟩,⟨6230, by decide⟩,⟨6231, by decide⟩,⟨6232, by decide⟩,⟨6233, by decide⟩,⟨6234, by decide⟩]
def part6 : List (Fin 77381) := [⟨6235, by decide⟩,⟨6236, by decide⟩,⟨6237, by decide⟩,⟨6238, by decide⟩,⟨6239, by decide⟩,⟨6240, by decide⟩,⟨6241, by decide⟩,⟨6242, by decide⟩,⟨6243, by decide⟩,⟨6244, by decide⟩,⟨6245, by decide⟩,⟨6246, by decide⟩,⟨6247, by decide⟩,⟨6248, by decide⟩,⟨6249, by decide⟩,⟨6250, by decide⟩]
def part7 : List (Fin 77381) := [⟨6251, by decide⟩,⟨6252, by decide⟩,⟨6253, by decide⟩,⟨6254, by decide⟩,⟨6255, by decide⟩,⟨6256, by decide⟩,⟨6257, by decide⟩,⟨6258, by decide⟩,⟨6259, by decide⟩,⟨6260, by decide⟩,⟨6261, by decide⟩,⟨6262, by decide⟩,⟨6263, by decide⟩,⟨6264, by decide⟩,⟨6265, by decide⟩,⟨6266, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 6139 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 6139 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_06139
