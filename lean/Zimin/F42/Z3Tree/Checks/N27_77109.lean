import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N27_77109`: IDs 77109 … 77236

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 77109 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N27_77109
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨77109, by decide⟩,⟨77110, by decide⟩,⟨77111, by decide⟩,⟨77112, by decide⟩,⟨77113, by decide⟩,⟨77114, by decide⟩,⟨77115, by decide⟩,⟨77116, by decide⟩,⟨77117, by decide⟩,⟨77118, by decide⟩,⟨77119, by decide⟩,⟨77120, by decide⟩,⟨77121, by decide⟩,⟨77122, by decide⟩,⟨77123, by decide⟩,⟨77124, by decide⟩]
def part1 : List (Fin 77381) := [⟨77125, by decide⟩,⟨77126, by decide⟩,⟨77127, by decide⟩,⟨77128, by decide⟩,⟨77129, by decide⟩,⟨77130, by decide⟩,⟨77131, by decide⟩,⟨77132, by decide⟩,⟨77133, by decide⟩,⟨77134, by decide⟩,⟨77135, by decide⟩,⟨77136, by decide⟩,⟨77137, by decide⟩,⟨77138, by decide⟩,⟨77139, by decide⟩,⟨77140, by decide⟩]
def part2 : List (Fin 77381) := [⟨77141, by decide⟩,⟨77142, by decide⟩,⟨77143, by decide⟩,⟨77144, by decide⟩,⟨77145, by decide⟩,⟨77146, by decide⟩,⟨77147, by decide⟩,⟨77148, by decide⟩,⟨77149, by decide⟩,⟨77150, by decide⟩,⟨77151, by decide⟩,⟨77152, by decide⟩,⟨77153, by decide⟩,⟨77154, by decide⟩,⟨77155, by decide⟩,⟨77156, by decide⟩]
def part3 : List (Fin 77381) := [⟨77157, by decide⟩,⟨77158, by decide⟩,⟨77159, by decide⟩,⟨77160, by decide⟩,⟨77161, by decide⟩,⟨77162, by decide⟩,⟨77163, by decide⟩,⟨77164, by decide⟩,⟨77165, by decide⟩,⟨77166, by decide⟩,⟨77167, by decide⟩,⟨77168, by decide⟩,⟨77169, by decide⟩,⟨77170, by decide⟩,⟨77171, by decide⟩,⟨77172, by decide⟩]
def part4 : List (Fin 77381) := [⟨77173, by decide⟩,⟨77174, by decide⟩,⟨77175, by decide⟩,⟨77176, by decide⟩,⟨77177, by decide⟩,⟨77178, by decide⟩,⟨77179, by decide⟩,⟨77180, by decide⟩,⟨77181, by decide⟩,⟨77182, by decide⟩,⟨77183, by decide⟩,⟨77184, by decide⟩,⟨77185, by decide⟩,⟨77186, by decide⟩,⟨77187, by decide⟩,⟨77188, by decide⟩]
def part5 : List (Fin 77381) := [⟨77189, by decide⟩,⟨77190, by decide⟩,⟨77191, by decide⟩,⟨77192, by decide⟩,⟨77193, by decide⟩,⟨77194, by decide⟩,⟨77195, by decide⟩,⟨77196, by decide⟩,⟨77197, by decide⟩,⟨77198, by decide⟩,⟨77199, by decide⟩,⟨77200, by decide⟩,⟨77201, by decide⟩,⟨77202, by decide⟩,⟨77203, by decide⟩,⟨77204, by decide⟩]
def part6 : List (Fin 77381) := [⟨77205, by decide⟩,⟨77206, by decide⟩,⟨77207, by decide⟩,⟨77208, by decide⟩,⟨77209, by decide⟩,⟨77210, by decide⟩,⟨77211, by decide⟩,⟨77212, by decide⟩,⟨77213, by decide⟩,⟨77214, by decide⟩,⟨77215, by decide⟩,⟨77216, by decide⟩,⟨77217, by decide⟩,⟨77218, by decide⟩,⟨77219, by decide⟩,⟨77220, by decide⟩]
def part7 : List (Fin 77381) := [⟨77221, by decide⟩,⟨77222, by decide⟩,⟨77223, by decide⟩,⟨77224, by decide⟩,⟨77225, by decide⟩,⟨77226, by decide⟩,⟨77227, by decide⟩,⟨77228, by decide⟩,⟨77229, by decide⟩,⟨77230, by decide⟩,⟨77231, by decide⟩,⟨77232, by decide⟩,⟨77233, by decide⟩,⟨77234, by decide⟩,⟨77235, by decide⟩,⟨77236, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 77109 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 77109 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N27_77109
