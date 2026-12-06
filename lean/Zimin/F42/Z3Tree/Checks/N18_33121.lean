import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_33121`: IDs 33121 … 33248

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 33121 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_33121
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨33121, by decide⟩,⟨33122, by decide⟩,⟨33123, by decide⟩,⟨33124, by decide⟩,⟨33125, by decide⟩,⟨33126, by decide⟩,⟨33127, by decide⟩,⟨33128, by decide⟩,⟨33129, by decide⟩,⟨33130, by decide⟩,⟨33131, by decide⟩,⟨33132, by decide⟩,⟨33133, by decide⟩,⟨33134, by decide⟩,⟨33135, by decide⟩,⟨33136, by decide⟩]
def part1 : List (Fin 77381) := [⟨33137, by decide⟩,⟨33138, by decide⟩,⟨33139, by decide⟩,⟨33140, by decide⟩,⟨33141, by decide⟩,⟨33142, by decide⟩,⟨33143, by decide⟩,⟨33144, by decide⟩,⟨33145, by decide⟩,⟨33146, by decide⟩,⟨33147, by decide⟩,⟨33148, by decide⟩,⟨33149, by decide⟩,⟨33150, by decide⟩,⟨33151, by decide⟩,⟨33152, by decide⟩]
def part2 : List (Fin 77381) := [⟨33153, by decide⟩,⟨33154, by decide⟩,⟨33155, by decide⟩,⟨33156, by decide⟩,⟨33157, by decide⟩,⟨33158, by decide⟩,⟨33159, by decide⟩,⟨33160, by decide⟩,⟨33161, by decide⟩,⟨33162, by decide⟩,⟨33163, by decide⟩,⟨33164, by decide⟩,⟨33165, by decide⟩,⟨33166, by decide⟩,⟨33167, by decide⟩,⟨33168, by decide⟩]
def part3 : List (Fin 77381) := [⟨33169, by decide⟩,⟨33170, by decide⟩,⟨33171, by decide⟩,⟨33172, by decide⟩,⟨33173, by decide⟩,⟨33174, by decide⟩,⟨33175, by decide⟩,⟨33176, by decide⟩,⟨33177, by decide⟩,⟨33178, by decide⟩,⟨33179, by decide⟩,⟨33180, by decide⟩,⟨33181, by decide⟩,⟨33182, by decide⟩,⟨33183, by decide⟩,⟨33184, by decide⟩]
def part4 : List (Fin 77381) := [⟨33185, by decide⟩,⟨33186, by decide⟩,⟨33187, by decide⟩,⟨33188, by decide⟩,⟨33189, by decide⟩,⟨33190, by decide⟩,⟨33191, by decide⟩,⟨33192, by decide⟩,⟨33193, by decide⟩,⟨33194, by decide⟩,⟨33195, by decide⟩,⟨33196, by decide⟩,⟨33197, by decide⟩,⟨33198, by decide⟩,⟨33199, by decide⟩,⟨33200, by decide⟩]
def part5 : List (Fin 77381) := [⟨33201, by decide⟩,⟨33202, by decide⟩,⟨33203, by decide⟩,⟨33204, by decide⟩,⟨33205, by decide⟩,⟨33206, by decide⟩,⟨33207, by decide⟩,⟨33208, by decide⟩,⟨33209, by decide⟩,⟨33210, by decide⟩,⟨33211, by decide⟩,⟨33212, by decide⟩,⟨33213, by decide⟩,⟨33214, by decide⟩,⟨33215, by decide⟩,⟨33216, by decide⟩]
def part6 : List (Fin 77381) := [⟨33217, by decide⟩,⟨33218, by decide⟩,⟨33219, by decide⟩,⟨33220, by decide⟩,⟨33221, by decide⟩,⟨33222, by decide⟩,⟨33223, by decide⟩,⟨33224, by decide⟩,⟨33225, by decide⟩,⟨33226, by decide⟩,⟨33227, by decide⟩,⟨33228, by decide⟩,⟨33229, by decide⟩,⟨33230, by decide⟩,⟨33231, by decide⟩,⟨33232, by decide⟩]
def part7 : List (Fin 77381) := [⟨33233, by decide⟩,⟨33234, by decide⟩,⟨33235, by decide⟩,⟨33236, by decide⟩,⟨33237, by decide⟩,⟨33238, by decide⟩,⟨33239, by decide⟩,⟨33240, by decide⟩,⟨33241, by decide⟩,⟨33242, by decide⟩,⟨33243, by decide⟩,⟨33244, by decide⟩,⟨33245, by decide⟩,⟨33246, by decide⟩,⟨33247, by decide⟩,⟨33248, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 33121 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 33121 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_33121
