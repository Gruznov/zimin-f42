import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_49107`: IDs 49107 … 49234

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 49107 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_49107
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨49107, by decide⟩,⟨49108, by decide⟩,⟨49109, by decide⟩,⟨49110, by decide⟩,⟨49111, by decide⟩,⟨49112, by decide⟩,⟨49113, by decide⟩,⟨49114, by decide⟩,⟨49115, by decide⟩,⟨49116, by decide⟩,⟨49117, by decide⟩,⟨49118, by decide⟩,⟨49119, by decide⟩,⟨49120, by decide⟩,⟨49121, by decide⟩,⟨49122, by decide⟩]
def part1 : List (Fin 77381) := [⟨49123, by decide⟩,⟨49124, by decide⟩,⟨49125, by decide⟩,⟨49126, by decide⟩,⟨49127, by decide⟩,⟨49128, by decide⟩,⟨49129, by decide⟩,⟨49130, by decide⟩,⟨49131, by decide⟩,⟨49132, by decide⟩,⟨49133, by decide⟩,⟨49134, by decide⟩,⟨49135, by decide⟩,⟨49136, by decide⟩,⟨49137, by decide⟩,⟨49138, by decide⟩]
def part2 : List (Fin 77381) := [⟨49139, by decide⟩,⟨49140, by decide⟩,⟨49141, by decide⟩,⟨49142, by decide⟩,⟨49143, by decide⟩,⟨49144, by decide⟩,⟨49145, by decide⟩,⟨49146, by decide⟩,⟨49147, by decide⟩,⟨49148, by decide⟩,⟨49149, by decide⟩,⟨49150, by decide⟩,⟨49151, by decide⟩,⟨49152, by decide⟩,⟨49153, by decide⟩,⟨49154, by decide⟩]
def part3 : List (Fin 77381) := [⟨49155, by decide⟩,⟨49156, by decide⟩,⟨49157, by decide⟩,⟨49158, by decide⟩,⟨49159, by decide⟩,⟨49160, by decide⟩,⟨49161, by decide⟩,⟨49162, by decide⟩,⟨49163, by decide⟩,⟨49164, by decide⟩,⟨49165, by decide⟩,⟨49166, by decide⟩,⟨49167, by decide⟩,⟨49168, by decide⟩,⟨49169, by decide⟩,⟨49170, by decide⟩]
def part4 : List (Fin 77381) := [⟨49171, by decide⟩,⟨49172, by decide⟩,⟨49173, by decide⟩,⟨49174, by decide⟩,⟨49175, by decide⟩,⟨49176, by decide⟩,⟨49177, by decide⟩,⟨49178, by decide⟩,⟨49179, by decide⟩,⟨49180, by decide⟩,⟨49181, by decide⟩,⟨49182, by decide⟩,⟨49183, by decide⟩,⟨49184, by decide⟩,⟨49185, by decide⟩,⟨49186, by decide⟩]
def part5 : List (Fin 77381) := [⟨49187, by decide⟩,⟨49188, by decide⟩,⟨49189, by decide⟩,⟨49190, by decide⟩,⟨49191, by decide⟩,⟨49192, by decide⟩,⟨49193, by decide⟩,⟨49194, by decide⟩,⟨49195, by decide⟩,⟨49196, by decide⟩,⟨49197, by decide⟩,⟨49198, by decide⟩,⟨49199, by decide⟩,⟨49200, by decide⟩,⟨49201, by decide⟩,⟨49202, by decide⟩]
def part6 : List (Fin 77381) := [⟨49203, by decide⟩,⟨49204, by decide⟩,⟨49205, by decide⟩,⟨49206, by decide⟩,⟨49207, by decide⟩,⟨49208, by decide⟩,⟨49209, by decide⟩,⟨49210, by decide⟩,⟨49211, by decide⟩,⟨49212, by decide⟩,⟨49213, by decide⟩,⟨49214, by decide⟩,⟨49215, by decide⟩,⟨49216, by decide⟩,⟨49217, by decide⟩,⟨49218, by decide⟩]
def part7 : List (Fin 77381) := [⟨49219, by decide⟩,⟨49220, by decide⟩,⟨49221, by decide⟩,⟨49222, by decide⟩,⟨49223, by decide⟩,⟨49224, by decide⟩,⟨49225, by decide⟩,⟨49226, by decide⟩,⟨49227, by decide⟩,⟨49228, by decide⟩,⟨49229, by decide⟩,⟨49230, by decide⟩,⟨49231, by decide⟩,⟨49232, by decide⟩,⟨49233, by decide⟩,⟨49234, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 49107 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 49107 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_49107
