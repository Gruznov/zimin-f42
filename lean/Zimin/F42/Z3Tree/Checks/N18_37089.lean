import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_37089`: IDs 37089 … 37216

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 37089 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_37089
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨37089, by decide⟩,⟨37090, by decide⟩,⟨37091, by decide⟩,⟨37092, by decide⟩,⟨37093, by decide⟩,⟨37094, by decide⟩,⟨37095, by decide⟩,⟨37096, by decide⟩,⟨37097, by decide⟩,⟨37098, by decide⟩,⟨37099, by decide⟩,⟨37100, by decide⟩,⟨37101, by decide⟩,⟨37102, by decide⟩,⟨37103, by decide⟩,⟨37104, by decide⟩]
def part1 : List (Fin 77381) := [⟨37105, by decide⟩,⟨37106, by decide⟩,⟨37107, by decide⟩,⟨37108, by decide⟩,⟨37109, by decide⟩,⟨37110, by decide⟩,⟨37111, by decide⟩,⟨37112, by decide⟩,⟨37113, by decide⟩,⟨37114, by decide⟩,⟨37115, by decide⟩,⟨37116, by decide⟩,⟨37117, by decide⟩,⟨37118, by decide⟩,⟨37119, by decide⟩,⟨37120, by decide⟩]
def part2 : List (Fin 77381) := [⟨37121, by decide⟩,⟨37122, by decide⟩,⟨37123, by decide⟩,⟨37124, by decide⟩,⟨37125, by decide⟩,⟨37126, by decide⟩,⟨37127, by decide⟩,⟨37128, by decide⟩,⟨37129, by decide⟩,⟨37130, by decide⟩,⟨37131, by decide⟩,⟨37132, by decide⟩,⟨37133, by decide⟩,⟨37134, by decide⟩,⟨37135, by decide⟩,⟨37136, by decide⟩]
def part3 : List (Fin 77381) := [⟨37137, by decide⟩,⟨37138, by decide⟩,⟨37139, by decide⟩,⟨37140, by decide⟩,⟨37141, by decide⟩,⟨37142, by decide⟩,⟨37143, by decide⟩,⟨37144, by decide⟩,⟨37145, by decide⟩,⟨37146, by decide⟩,⟨37147, by decide⟩,⟨37148, by decide⟩,⟨37149, by decide⟩,⟨37150, by decide⟩,⟨37151, by decide⟩,⟨37152, by decide⟩]
def part4 : List (Fin 77381) := [⟨37153, by decide⟩,⟨37154, by decide⟩,⟨37155, by decide⟩,⟨37156, by decide⟩,⟨37157, by decide⟩,⟨37158, by decide⟩,⟨37159, by decide⟩,⟨37160, by decide⟩,⟨37161, by decide⟩,⟨37162, by decide⟩,⟨37163, by decide⟩,⟨37164, by decide⟩,⟨37165, by decide⟩,⟨37166, by decide⟩,⟨37167, by decide⟩,⟨37168, by decide⟩]
def part5 : List (Fin 77381) := [⟨37169, by decide⟩,⟨37170, by decide⟩,⟨37171, by decide⟩,⟨37172, by decide⟩,⟨37173, by decide⟩,⟨37174, by decide⟩,⟨37175, by decide⟩,⟨37176, by decide⟩,⟨37177, by decide⟩,⟨37178, by decide⟩,⟨37179, by decide⟩,⟨37180, by decide⟩,⟨37181, by decide⟩,⟨37182, by decide⟩,⟨37183, by decide⟩,⟨37184, by decide⟩]
def part6 : List (Fin 77381) := [⟨37185, by decide⟩,⟨37186, by decide⟩,⟨37187, by decide⟩,⟨37188, by decide⟩,⟨37189, by decide⟩,⟨37190, by decide⟩,⟨37191, by decide⟩,⟨37192, by decide⟩,⟨37193, by decide⟩,⟨37194, by decide⟩,⟨37195, by decide⟩,⟨37196, by decide⟩,⟨37197, by decide⟩,⟨37198, by decide⟩,⟨37199, by decide⟩,⟨37200, by decide⟩]
def part7 : List (Fin 77381) := [⟨37201, by decide⟩,⟨37202, by decide⟩,⟨37203, by decide⟩,⟨37204, by decide⟩,⟨37205, by decide⟩,⟨37206, by decide⟩,⟨37207, by decide⟩,⟨37208, by decide⟩,⟨37209, by decide⟩,⟨37210, by decide⟩,⟨37211, by decide⟩,⟨37212, by decide⟩,⟨37213, by decide⟩,⟨37214, by decide⟩,⟨37215, by decide⟩,⟨37216, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 37089 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 37089 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_37089
