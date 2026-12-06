import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_59035`: IDs 59035 … 59162

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 59035 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_59035
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨59035, by decide⟩,⟨59036, by decide⟩,⟨59037, by decide⟩,⟨59038, by decide⟩,⟨59039, by decide⟩,⟨59040, by decide⟩,⟨59041, by decide⟩,⟨59042, by decide⟩,⟨59043, by decide⟩,⟨59044, by decide⟩,⟨59045, by decide⟩,⟨59046, by decide⟩,⟨59047, by decide⟩,⟨59048, by decide⟩,⟨59049, by decide⟩,⟨59050, by decide⟩]
def part1 : List (Fin 77381) := [⟨59051, by decide⟩,⟨59052, by decide⟩,⟨59053, by decide⟩,⟨59054, by decide⟩,⟨59055, by decide⟩,⟨59056, by decide⟩,⟨59057, by decide⟩,⟨59058, by decide⟩,⟨59059, by decide⟩,⟨59060, by decide⟩,⟨59061, by decide⟩,⟨59062, by decide⟩,⟨59063, by decide⟩,⟨59064, by decide⟩,⟨59065, by decide⟩,⟨59066, by decide⟩]
def part2 : List (Fin 77381) := [⟨59067, by decide⟩,⟨59068, by decide⟩,⟨59069, by decide⟩,⟨59070, by decide⟩,⟨59071, by decide⟩,⟨59072, by decide⟩,⟨59073, by decide⟩,⟨59074, by decide⟩,⟨59075, by decide⟩,⟨59076, by decide⟩,⟨59077, by decide⟩,⟨59078, by decide⟩,⟨59079, by decide⟩,⟨59080, by decide⟩,⟨59081, by decide⟩,⟨59082, by decide⟩]
def part3 : List (Fin 77381) := [⟨59083, by decide⟩,⟨59084, by decide⟩,⟨59085, by decide⟩,⟨59086, by decide⟩,⟨59087, by decide⟩,⟨59088, by decide⟩,⟨59089, by decide⟩,⟨59090, by decide⟩,⟨59091, by decide⟩,⟨59092, by decide⟩,⟨59093, by decide⟩,⟨59094, by decide⟩,⟨59095, by decide⟩,⟨59096, by decide⟩,⟨59097, by decide⟩,⟨59098, by decide⟩]
def part4 : List (Fin 77381) := [⟨59099, by decide⟩,⟨59100, by decide⟩,⟨59101, by decide⟩,⟨59102, by decide⟩,⟨59103, by decide⟩,⟨59104, by decide⟩,⟨59105, by decide⟩,⟨59106, by decide⟩,⟨59107, by decide⟩,⟨59108, by decide⟩,⟨59109, by decide⟩,⟨59110, by decide⟩,⟨59111, by decide⟩,⟨59112, by decide⟩,⟨59113, by decide⟩,⟨59114, by decide⟩]
def part5 : List (Fin 77381) := [⟨59115, by decide⟩,⟨59116, by decide⟩,⟨59117, by decide⟩,⟨59118, by decide⟩,⟨59119, by decide⟩,⟨59120, by decide⟩,⟨59121, by decide⟩,⟨59122, by decide⟩,⟨59123, by decide⟩,⟨59124, by decide⟩,⟨59125, by decide⟩,⟨59126, by decide⟩,⟨59127, by decide⟩,⟨59128, by decide⟩,⟨59129, by decide⟩,⟨59130, by decide⟩]
def part6 : List (Fin 77381) := [⟨59131, by decide⟩,⟨59132, by decide⟩,⟨59133, by decide⟩,⟨59134, by decide⟩,⟨59135, by decide⟩,⟨59136, by decide⟩,⟨59137, by decide⟩,⟨59138, by decide⟩,⟨59139, by decide⟩,⟨59140, by decide⟩,⟨59141, by decide⟩,⟨59142, by decide⟩,⟨59143, by decide⟩,⟨59144, by decide⟩,⟨59145, by decide⟩,⟨59146, by decide⟩]
def part7 : List (Fin 77381) := [⟨59147, by decide⟩,⟨59148, by decide⟩,⟨59149, by decide⟩,⟨59150, by decide⟩,⟨59151, by decide⟩,⟨59152, by decide⟩,⟨59153, by decide⟩,⟨59154, by decide⟩,⟨59155, by decide⟩,⟨59156, by decide⟩,⟨59157, by decide⟩,⟨59158, by decide⟩,⟨59159, by decide⟩,⟨59160, by decide⟩,⟨59161, by decide⟩,⟨59162, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 59035 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 59035 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_59035
