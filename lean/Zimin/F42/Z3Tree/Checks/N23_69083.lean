import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_69083`: IDs 69083 … 69210

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 69083 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_69083
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨69083, by decide⟩,⟨69084, by decide⟩,⟨69085, by decide⟩,⟨69086, by decide⟩,⟨69087, by decide⟩,⟨69088, by decide⟩,⟨69089, by decide⟩,⟨69090, by decide⟩,⟨69091, by decide⟩,⟨69092, by decide⟩,⟨69093, by decide⟩,⟨69094, by decide⟩,⟨69095, by decide⟩,⟨69096, by decide⟩,⟨69097, by decide⟩,⟨69098, by decide⟩]
def part1 : List (Fin 77381) := [⟨69099, by decide⟩,⟨69100, by decide⟩,⟨69101, by decide⟩,⟨69102, by decide⟩,⟨69103, by decide⟩,⟨69104, by decide⟩,⟨69105, by decide⟩,⟨69106, by decide⟩,⟨69107, by decide⟩,⟨69108, by decide⟩,⟨69109, by decide⟩,⟨69110, by decide⟩,⟨69111, by decide⟩,⟨69112, by decide⟩,⟨69113, by decide⟩,⟨69114, by decide⟩]
def part2 : List (Fin 77381) := [⟨69115, by decide⟩,⟨69116, by decide⟩,⟨69117, by decide⟩,⟨69118, by decide⟩,⟨69119, by decide⟩,⟨69120, by decide⟩,⟨69121, by decide⟩,⟨69122, by decide⟩,⟨69123, by decide⟩,⟨69124, by decide⟩,⟨69125, by decide⟩,⟨69126, by decide⟩,⟨69127, by decide⟩,⟨69128, by decide⟩,⟨69129, by decide⟩,⟨69130, by decide⟩]
def part3 : List (Fin 77381) := [⟨69131, by decide⟩,⟨69132, by decide⟩,⟨69133, by decide⟩,⟨69134, by decide⟩,⟨69135, by decide⟩,⟨69136, by decide⟩,⟨69137, by decide⟩,⟨69138, by decide⟩,⟨69139, by decide⟩,⟨69140, by decide⟩,⟨69141, by decide⟩,⟨69142, by decide⟩,⟨69143, by decide⟩,⟨69144, by decide⟩,⟨69145, by decide⟩,⟨69146, by decide⟩]
def part4 : List (Fin 77381) := [⟨69147, by decide⟩,⟨69148, by decide⟩,⟨69149, by decide⟩,⟨69150, by decide⟩,⟨69151, by decide⟩,⟨69152, by decide⟩,⟨69153, by decide⟩,⟨69154, by decide⟩,⟨69155, by decide⟩,⟨69156, by decide⟩,⟨69157, by decide⟩,⟨69158, by decide⟩,⟨69159, by decide⟩,⟨69160, by decide⟩,⟨69161, by decide⟩,⟨69162, by decide⟩]
def part5 : List (Fin 77381) := [⟨69163, by decide⟩,⟨69164, by decide⟩,⟨69165, by decide⟩,⟨69166, by decide⟩,⟨69167, by decide⟩,⟨69168, by decide⟩,⟨69169, by decide⟩,⟨69170, by decide⟩,⟨69171, by decide⟩,⟨69172, by decide⟩,⟨69173, by decide⟩,⟨69174, by decide⟩,⟨69175, by decide⟩,⟨69176, by decide⟩,⟨69177, by decide⟩,⟨69178, by decide⟩]
def part6 : List (Fin 77381) := [⟨69179, by decide⟩,⟨69180, by decide⟩,⟨69181, by decide⟩,⟨69182, by decide⟩,⟨69183, by decide⟩,⟨69184, by decide⟩,⟨69185, by decide⟩,⟨69186, by decide⟩,⟨69187, by decide⟩,⟨69188, by decide⟩,⟨69189, by decide⟩,⟨69190, by decide⟩,⟨69191, by decide⟩,⟨69192, by decide⟩,⟨69193, by decide⟩,⟨69194, by decide⟩]
def part7 : List (Fin 77381) := [⟨69195, by decide⟩,⟨69196, by decide⟩,⟨69197, by decide⟩,⟨69198, by decide⟩,⟨69199, by decide⟩,⟨69200, by decide⟩,⟨69201, by decide⟩,⟨69202, by decide⟩,⟨69203, by decide⟩,⟨69204, by decide⟩,⟨69205, by decide⟩,⟨69206, by decide⟩,⟨69207, by decide⟩,⟨69208, by decide⟩,⟨69209, by decide⟩,⟨69210, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 69083 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 69083 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_69083
