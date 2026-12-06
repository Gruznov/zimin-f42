import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_61083`: IDs 61083 … 61210

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 61083 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_61083
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨61083, by decide⟩,⟨61084, by decide⟩,⟨61085, by decide⟩,⟨61086, by decide⟩,⟨61087, by decide⟩,⟨61088, by decide⟩,⟨61089, by decide⟩,⟨61090, by decide⟩,⟨61091, by decide⟩,⟨61092, by decide⟩,⟨61093, by decide⟩,⟨61094, by decide⟩,⟨61095, by decide⟩,⟨61096, by decide⟩,⟨61097, by decide⟩,⟨61098, by decide⟩]
def part1 : List (Fin 77381) := [⟨61099, by decide⟩,⟨61100, by decide⟩,⟨61101, by decide⟩,⟨61102, by decide⟩,⟨61103, by decide⟩,⟨61104, by decide⟩,⟨61105, by decide⟩,⟨61106, by decide⟩,⟨61107, by decide⟩,⟨61108, by decide⟩,⟨61109, by decide⟩,⟨61110, by decide⟩,⟨61111, by decide⟩,⟨61112, by decide⟩,⟨61113, by decide⟩,⟨61114, by decide⟩]
def part2 : List (Fin 77381) := [⟨61115, by decide⟩,⟨61116, by decide⟩,⟨61117, by decide⟩,⟨61118, by decide⟩,⟨61119, by decide⟩,⟨61120, by decide⟩,⟨61121, by decide⟩,⟨61122, by decide⟩,⟨61123, by decide⟩,⟨61124, by decide⟩,⟨61125, by decide⟩,⟨61126, by decide⟩,⟨61127, by decide⟩,⟨61128, by decide⟩,⟨61129, by decide⟩,⟨61130, by decide⟩]
def part3 : List (Fin 77381) := [⟨61131, by decide⟩,⟨61132, by decide⟩,⟨61133, by decide⟩,⟨61134, by decide⟩,⟨61135, by decide⟩,⟨61136, by decide⟩,⟨61137, by decide⟩,⟨61138, by decide⟩,⟨61139, by decide⟩,⟨61140, by decide⟩,⟨61141, by decide⟩,⟨61142, by decide⟩,⟨61143, by decide⟩,⟨61144, by decide⟩,⟨61145, by decide⟩,⟨61146, by decide⟩]
def part4 : List (Fin 77381) := [⟨61147, by decide⟩,⟨61148, by decide⟩,⟨61149, by decide⟩,⟨61150, by decide⟩,⟨61151, by decide⟩,⟨61152, by decide⟩,⟨61153, by decide⟩,⟨61154, by decide⟩,⟨61155, by decide⟩,⟨61156, by decide⟩,⟨61157, by decide⟩,⟨61158, by decide⟩,⟨61159, by decide⟩,⟨61160, by decide⟩,⟨61161, by decide⟩,⟨61162, by decide⟩]
def part5 : List (Fin 77381) := [⟨61163, by decide⟩,⟨61164, by decide⟩,⟨61165, by decide⟩,⟨61166, by decide⟩,⟨61167, by decide⟩,⟨61168, by decide⟩,⟨61169, by decide⟩,⟨61170, by decide⟩,⟨61171, by decide⟩,⟨61172, by decide⟩,⟨61173, by decide⟩,⟨61174, by decide⟩,⟨61175, by decide⟩,⟨61176, by decide⟩,⟨61177, by decide⟩,⟨61178, by decide⟩]
def part6 : List (Fin 77381) := [⟨61179, by decide⟩,⟨61180, by decide⟩,⟨61181, by decide⟩,⟨61182, by decide⟩,⟨61183, by decide⟩,⟨61184, by decide⟩,⟨61185, by decide⟩,⟨61186, by decide⟩,⟨61187, by decide⟩,⟨61188, by decide⟩,⟨61189, by decide⟩,⟨61190, by decide⟩,⟨61191, by decide⟩,⟨61192, by decide⟩,⟨61193, by decide⟩,⟨61194, by decide⟩]
def part7 : List (Fin 77381) := [⟨61195, by decide⟩,⟨61196, by decide⟩,⟨61197, by decide⟩,⟨61198, by decide⟩,⟨61199, by decide⟩,⟨61200, by decide⟩,⟨61201, by decide⟩,⟨61202, by decide⟩,⟨61203, by decide⟩,⟨61204, by decide⟩,⟨61205, by decide⟩,⟨61206, by decide⟩,⟨61207, by decide⟩,⟨61208, by decide⟩,⟨61209, by decide⟩,⟨61210, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 61083 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 61083 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_61083
