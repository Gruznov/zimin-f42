import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_38051`: IDs 38051 … 38178

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 38051 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_38051
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨38051, by decide⟩,⟨38052, by decide⟩,⟨38053, by decide⟩,⟨38054, by decide⟩,⟨38055, by decide⟩,⟨38056, by decide⟩,⟨38057, by decide⟩,⟨38058, by decide⟩,⟨38059, by decide⟩,⟨38060, by decide⟩,⟨38061, by decide⟩,⟨38062, by decide⟩,⟨38063, by decide⟩,⟨38064, by decide⟩,⟨38065, by decide⟩,⟨38066, by decide⟩]
def part1 : List (Fin 77381) := [⟨38067, by decide⟩,⟨38068, by decide⟩,⟨38069, by decide⟩,⟨38070, by decide⟩,⟨38071, by decide⟩,⟨38072, by decide⟩,⟨38073, by decide⟩,⟨38074, by decide⟩,⟨38075, by decide⟩,⟨38076, by decide⟩,⟨38077, by decide⟩,⟨38078, by decide⟩,⟨38079, by decide⟩,⟨38080, by decide⟩,⟨38081, by decide⟩,⟨38082, by decide⟩]
def part2 : List (Fin 77381) := [⟨38083, by decide⟩,⟨38084, by decide⟩,⟨38085, by decide⟩,⟨38086, by decide⟩,⟨38087, by decide⟩,⟨38088, by decide⟩,⟨38089, by decide⟩,⟨38090, by decide⟩,⟨38091, by decide⟩,⟨38092, by decide⟩,⟨38093, by decide⟩,⟨38094, by decide⟩,⟨38095, by decide⟩,⟨38096, by decide⟩,⟨38097, by decide⟩,⟨38098, by decide⟩]
def part3 : List (Fin 77381) := [⟨38099, by decide⟩,⟨38100, by decide⟩,⟨38101, by decide⟩,⟨38102, by decide⟩,⟨38103, by decide⟩,⟨38104, by decide⟩,⟨38105, by decide⟩,⟨38106, by decide⟩,⟨38107, by decide⟩,⟨38108, by decide⟩,⟨38109, by decide⟩,⟨38110, by decide⟩,⟨38111, by decide⟩,⟨38112, by decide⟩,⟨38113, by decide⟩,⟨38114, by decide⟩]
def part4 : List (Fin 77381) := [⟨38115, by decide⟩,⟨38116, by decide⟩,⟨38117, by decide⟩,⟨38118, by decide⟩,⟨38119, by decide⟩,⟨38120, by decide⟩,⟨38121, by decide⟩,⟨38122, by decide⟩,⟨38123, by decide⟩,⟨38124, by decide⟩,⟨38125, by decide⟩,⟨38126, by decide⟩,⟨38127, by decide⟩,⟨38128, by decide⟩,⟨38129, by decide⟩,⟨38130, by decide⟩]
def part5 : List (Fin 77381) := [⟨38131, by decide⟩,⟨38132, by decide⟩,⟨38133, by decide⟩,⟨38134, by decide⟩,⟨38135, by decide⟩,⟨38136, by decide⟩,⟨38137, by decide⟩,⟨38138, by decide⟩,⟨38139, by decide⟩,⟨38140, by decide⟩,⟨38141, by decide⟩,⟨38142, by decide⟩,⟨38143, by decide⟩,⟨38144, by decide⟩,⟨38145, by decide⟩,⟨38146, by decide⟩]
def part6 : List (Fin 77381) := [⟨38147, by decide⟩,⟨38148, by decide⟩,⟨38149, by decide⟩,⟨38150, by decide⟩,⟨38151, by decide⟩,⟨38152, by decide⟩,⟨38153, by decide⟩,⟨38154, by decide⟩,⟨38155, by decide⟩,⟨38156, by decide⟩,⟨38157, by decide⟩,⟨38158, by decide⟩,⟨38159, by decide⟩,⟨38160, by decide⟩,⟨38161, by decide⟩,⟨38162, by decide⟩]
def part7 : List (Fin 77381) := [⟨38163, by decide⟩,⟨38164, by decide⟩,⟨38165, by decide⟩,⟨38166, by decide⟩,⟨38167, by decide⟩,⟨38168, by decide⟩,⟨38169, by decide⟩,⟨38170, by decide⟩,⟨38171, by decide⟩,⟨38172, by decide⟩,⟨38173, by decide⟩,⟨38174, by decide⟩,⟨38175, by decide⟩,⟨38176, by decide⟩,⟨38177, by decide⟩,⟨38178, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 38051 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 38051 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_38051
