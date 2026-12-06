import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_76061`: IDs 76061 … 76188

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 76061 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_76061
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨76061, by decide⟩,⟨76062, by decide⟩,⟨76063, by decide⟩,⟨76064, by decide⟩,⟨76065, by decide⟩,⟨76066, by decide⟩,⟨76067, by decide⟩,⟨76068, by decide⟩,⟨76069, by decide⟩,⟨76070, by decide⟩,⟨76071, by decide⟩,⟨76072, by decide⟩,⟨76073, by decide⟩,⟨76074, by decide⟩,⟨76075, by decide⟩,⟨76076, by decide⟩]
def part1 : List (Fin 77381) := [⟨76077, by decide⟩,⟨76078, by decide⟩,⟨76079, by decide⟩,⟨76080, by decide⟩,⟨76081, by decide⟩,⟨76082, by decide⟩,⟨76083, by decide⟩,⟨76084, by decide⟩,⟨76085, by decide⟩,⟨76086, by decide⟩,⟨76087, by decide⟩,⟨76088, by decide⟩,⟨76089, by decide⟩,⟨76090, by decide⟩,⟨76091, by decide⟩,⟨76092, by decide⟩]
def part2 : List (Fin 77381) := [⟨76093, by decide⟩,⟨76094, by decide⟩,⟨76095, by decide⟩,⟨76096, by decide⟩,⟨76097, by decide⟩,⟨76098, by decide⟩,⟨76099, by decide⟩,⟨76100, by decide⟩,⟨76101, by decide⟩,⟨76102, by decide⟩,⟨76103, by decide⟩,⟨76104, by decide⟩,⟨76105, by decide⟩,⟨76106, by decide⟩,⟨76107, by decide⟩,⟨76108, by decide⟩]
def part3 : List (Fin 77381) := [⟨76109, by decide⟩,⟨76110, by decide⟩,⟨76111, by decide⟩,⟨76112, by decide⟩,⟨76113, by decide⟩,⟨76114, by decide⟩,⟨76115, by decide⟩,⟨76116, by decide⟩,⟨76117, by decide⟩,⟨76118, by decide⟩,⟨76119, by decide⟩,⟨76120, by decide⟩,⟨76121, by decide⟩,⟨76122, by decide⟩,⟨76123, by decide⟩,⟨76124, by decide⟩]
def part4 : List (Fin 77381) := [⟨76125, by decide⟩,⟨76126, by decide⟩,⟨76127, by decide⟩,⟨76128, by decide⟩,⟨76129, by decide⟩,⟨76130, by decide⟩,⟨76131, by decide⟩,⟨76132, by decide⟩,⟨76133, by decide⟩,⟨76134, by decide⟩,⟨76135, by decide⟩,⟨76136, by decide⟩,⟨76137, by decide⟩,⟨76138, by decide⟩,⟨76139, by decide⟩,⟨76140, by decide⟩]
def part5 : List (Fin 77381) := [⟨76141, by decide⟩,⟨76142, by decide⟩,⟨76143, by decide⟩,⟨76144, by decide⟩,⟨76145, by decide⟩,⟨76146, by decide⟩,⟨76147, by decide⟩,⟨76148, by decide⟩,⟨76149, by decide⟩,⟨76150, by decide⟩,⟨76151, by decide⟩,⟨76152, by decide⟩,⟨76153, by decide⟩,⟨76154, by decide⟩,⟨76155, by decide⟩,⟨76156, by decide⟩]
def part6 : List (Fin 77381) := [⟨76157, by decide⟩,⟨76158, by decide⟩,⟨76159, by decide⟩,⟨76160, by decide⟩,⟨76161, by decide⟩,⟨76162, by decide⟩,⟨76163, by decide⟩,⟨76164, by decide⟩,⟨76165, by decide⟩,⟨76166, by decide⟩,⟨76167, by decide⟩,⟨76168, by decide⟩,⟨76169, by decide⟩,⟨76170, by decide⟩,⟨76171, by decide⟩,⟨76172, by decide⟩]
def part7 : List (Fin 77381) := [⟨76173, by decide⟩,⟨76174, by decide⟩,⟨76175, by decide⟩,⟨76176, by decide⟩,⟨76177, by decide⟩,⟨76178, by decide⟩,⟨76179, by decide⟩,⟨76180, by decide⟩,⟨76181, by decide⟩,⟨76182, by decide⟩,⟨76183, by decide⟩,⟨76184, by decide⟩,⟨76185, by decide⟩,⟨76186, by decide⟩,⟨76187, by decide⟩,⟨76188, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 76061 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 76061 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_76061
