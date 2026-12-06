import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_63043`: IDs 63043 … 63170

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 63043 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_63043
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨63043, by decide⟩,⟨63044, by decide⟩,⟨63045, by decide⟩,⟨63046, by decide⟩,⟨63047, by decide⟩,⟨63048, by decide⟩,⟨63049, by decide⟩,⟨63050, by decide⟩,⟨63051, by decide⟩,⟨63052, by decide⟩,⟨63053, by decide⟩,⟨63054, by decide⟩,⟨63055, by decide⟩,⟨63056, by decide⟩,⟨63057, by decide⟩,⟨63058, by decide⟩]
def part1 : List (Fin 77381) := [⟨63059, by decide⟩,⟨63060, by decide⟩,⟨63061, by decide⟩,⟨63062, by decide⟩,⟨63063, by decide⟩,⟨63064, by decide⟩,⟨63065, by decide⟩,⟨63066, by decide⟩,⟨63067, by decide⟩,⟨63068, by decide⟩,⟨63069, by decide⟩,⟨63070, by decide⟩,⟨63071, by decide⟩,⟨63072, by decide⟩,⟨63073, by decide⟩,⟨63074, by decide⟩]
def part2 : List (Fin 77381) := [⟨63075, by decide⟩,⟨63076, by decide⟩,⟨63077, by decide⟩,⟨63078, by decide⟩,⟨63079, by decide⟩,⟨63080, by decide⟩,⟨63081, by decide⟩,⟨63082, by decide⟩,⟨63083, by decide⟩,⟨63084, by decide⟩,⟨63085, by decide⟩,⟨63086, by decide⟩,⟨63087, by decide⟩,⟨63088, by decide⟩,⟨63089, by decide⟩,⟨63090, by decide⟩]
def part3 : List (Fin 77381) := [⟨63091, by decide⟩,⟨63092, by decide⟩,⟨63093, by decide⟩,⟨63094, by decide⟩,⟨63095, by decide⟩,⟨63096, by decide⟩,⟨63097, by decide⟩,⟨63098, by decide⟩,⟨63099, by decide⟩,⟨63100, by decide⟩,⟨63101, by decide⟩,⟨63102, by decide⟩,⟨63103, by decide⟩,⟨63104, by decide⟩,⟨63105, by decide⟩,⟨63106, by decide⟩]
def part4 : List (Fin 77381) := [⟨63107, by decide⟩,⟨63108, by decide⟩,⟨63109, by decide⟩,⟨63110, by decide⟩,⟨63111, by decide⟩,⟨63112, by decide⟩,⟨63113, by decide⟩,⟨63114, by decide⟩,⟨63115, by decide⟩,⟨63116, by decide⟩,⟨63117, by decide⟩,⟨63118, by decide⟩,⟨63119, by decide⟩,⟨63120, by decide⟩,⟨63121, by decide⟩,⟨63122, by decide⟩]
def part5 : List (Fin 77381) := [⟨63123, by decide⟩,⟨63124, by decide⟩,⟨63125, by decide⟩,⟨63126, by decide⟩,⟨63127, by decide⟩,⟨63128, by decide⟩,⟨63129, by decide⟩,⟨63130, by decide⟩,⟨63131, by decide⟩,⟨63132, by decide⟩,⟨63133, by decide⟩,⟨63134, by decide⟩,⟨63135, by decide⟩,⟨63136, by decide⟩,⟨63137, by decide⟩,⟨63138, by decide⟩]
def part6 : List (Fin 77381) := [⟨63139, by decide⟩,⟨63140, by decide⟩,⟨63141, by decide⟩,⟨63142, by decide⟩,⟨63143, by decide⟩,⟨63144, by decide⟩,⟨63145, by decide⟩,⟨63146, by decide⟩,⟨63147, by decide⟩,⟨63148, by decide⟩,⟨63149, by decide⟩,⟨63150, by decide⟩,⟨63151, by decide⟩,⟨63152, by decide⟩,⟨63153, by decide⟩,⟨63154, by decide⟩]
def part7 : List (Fin 77381) := [⟨63155, by decide⟩,⟨63156, by decide⟩,⟨63157, by decide⟩,⟨63158, by decide⟩,⟨63159, by decide⟩,⟨63160, by decide⟩,⟨63161, by decide⟩,⟨63162, by decide⟩,⟨63163, by decide⟩,⟨63164, by decide⟩,⟨63165, by decide⟩,⟨63166, by decide⟩,⟨63167, by decide⟩,⟨63168, by decide⟩,⟨63169, by decide⟩,⟨63170, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 63043 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 63043 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_63043
