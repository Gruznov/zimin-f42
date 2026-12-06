import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_53075`: IDs 53075 … 53202

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 53075 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_53075
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨53075, by decide⟩,⟨53076, by decide⟩,⟨53077, by decide⟩,⟨53078, by decide⟩,⟨53079, by decide⟩,⟨53080, by decide⟩,⟨53081, by decide⟩,⟨53082, by decide⟩,⟨53083, by decide⟩,⟨53084, by decide⟩,⟨53085, by decide⟩,⟨53086, by decide⟩,⟨53087, by decide⟩,⟨53088, by decide⟩,⟨53089, by decide⟩,⟨53090, by decide⟩]
def part1 : List (Fin 77381) := [⟨53091, by decide⟩,⟨53092, by decide⟩,⟨53093, by decide⟩,⟨53094, by decide⟩,⟨53095, by decide⟩,⟨53096, by decide⟩,⟨53097, by decide⟩,⟨53098, by decide⟩,⟨53099, by decide⟩,⟨53100, by decide⟩,⟨53101, by decide⟩,⟨53102, by decide⟩,⟨53103, by decide⟩,⟨53104, by decide⟩,⟨53105, by decide⟩,⟨53106, by decide⟩]
def part2 : List (Fin 77381) := [⟨53107, by decide⟩,⟨53108, by decide⟩,⟨53109, by decide⟩,⟨53110, by decide⟩,⟨53111, by decide⟩,⟨53112, by decide⟩,⟨53113, by decide⟩,⟨53114, by decide⟩,⟨53115, by decide⟩,⟨53116, by decide⟩,⟨53117, by decide⟩,⟨53118, by decide⟩,⟨53119, by decide⟩,⟨53120, by decide⟩,⟨53121, by decide⟩,⟨53122, by decide⟩]
def part3 : List (Fin 77381) := [⟨53123, by decide⟩,⟨53124, by decide⟩,⟨53125, by decide⟩,⟨53126, by decide⟩,⟨53127, by decide⟩,⟨53128, by decide⟩,⟨53129, by decide⟩,⟨53130, by decide⟩,⟨53131, by decide⟩,⟨53132, by decide⟩,⟨53133, by decide⟩,⟨53134, by decide⟩,⟨53135, by decide⟩,⟨53136, by decide⟩,⟨53137, by decide⟩,⟨53138, by decide⟩]
def part4 : List (Fin 77381) := [⟨53139, by decide⟩,⟨53140, by decide⟩,⟨53141, by decide⟩,⟨53142, by decide⟩,⟨53143, by decide⟩,⟨53144, by decide⟩,⟨53145, by decide⟩,⟨53146, by decide⟩,⟨53147, by decide⟩,⟨53148, by decide⟩,⟨53149, by decide⟩,⟨53150, by decide⟩,⟨53151, by decide⟩,⟨53152, by decide⟩,⟨53153, by decide⟩,⟨53154, by decide⟩]
def part5 : List (Fin 77381) := [⟨53155, by decide⟩,⟨53156, by decide⟩,⟨53157, by decide⟩,⟨53158, by decide⟩,⟨53159, by decide⟩,⟨53160, by decide⟩,⟨53161, by decide⟩,⟨53162, by decide⟩,⟨53163, by decide⟩,⟨53164, by decide⟩,⟨53165, by decide⟩,⟨53166, by decide⟩,⟨53167, by decide⟩,⟨53168, by decide⟩,⟨53169, by decide⟩,⟨53170, by decide⟩]
def part6 : List (Fin 77381) := [⟨53171, by decide⟩,⟨53172, by decide⟩,⟨53173, by decide⟩,⟨53174, by decide⟩,⟨53175, by decide⟩,⟨53176, by decide⟩,⟨53177, by decide⟩,⟨53178, by decide⟩,⟨53179, by decide⟩,⟨53180, by decide⟩,⟨53181, by decide⟩,⟨53182, by decide⟩,⟨53183, by decide⟩,⟨53184, by decide⟩,⟨53185, by decide⟩,⟨53186, by decide⟩]
def part7 : List (Fin 77381) := [⟨53187, by decide⟩,⟨53188, by decide⟩,⟨53189, by decide⟩,⟨53190, by decide⟩,⟨53191, by decide⟩,⟨53192, by decide⟩,⟨53193, by decide⟩,⟨53194, by decide⟩,⟨53195, by decide⟩,⟨53196, by decide⟩,⟨53197, by decide⟩,⟨53198, by decide⟩,⟨53199, by decide⟩,⟨53200, by decide⟩,⟨53201, by decide⟩,⟨53202, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 53075 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 53075 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_53075
