import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_28009`: IDs 28009 … 28136

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 28009 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_28009
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨28009, by decide⟩,⟨28010, by decide⟩,⟨28011, by decide⟩,⟨28012, by decide⟩,⟨28013, by decide⟩,⟨28014, by decide⟩,⟨28015, by decide⟩,⟨28016, by decide⟩,⟨28017, by decide⟩,⟨28018, by decide⟩,⟨28019, by decide⟩,⟨28020, by decide⟩,⟨28021, by decide⟩,⟨28022, by decide⟩,⟨28023, by decide⟩,⟨28024, by decide⟩]
def part1 : List (Fin 77381) := [⟨28025, by decide⟩,⟨28026, by decide⟩,⟨28027, by decide⟩,⟨28028, by decide⟩,⟨28029, by decide⟩,⟨28030, by decide⟩,⟨28031, by decide⟩,⟨28032, by decide⟩,⟨28033, by decide⟩,⟨28034, by decide⟩,⟨28035, by decide⟩,⟨28036, by decide⟩,⟨28037, by decide⟩,⟨28038, by decide⟩,⟨28039, by decide⟩,⟨28040, by decide⟩]
def part2 : List (Fin 77381) := [⟨28041, by decide⟩,⟨28042, by decide⟩,⟨28043, by decide⟩,⟨28044, by decide⟩,⟨28045, by decide⟩,⟨28046, by decide⟩,⟨28047, by decide⟩,⟨28048, by decide⟩,⟨28049, by decide⟩,⟨28050, by decide⟩,⟨28051, by decide⟩,⟨28052, by decide⟩,⟨28053, by decide⟩,⟨28054, by decide⟩,⟨28055, by decide⟩,⟨28056, by decide⟩]
def part3 : List (Fin 77381) := [⟨28057, by decide⟩,⟨28058, by decide⟩,⟨28059, by decide⟩,⟨28060, by decide⟩,⟨28061, by decide⟩,⟨28062, by decide⟩,⟨28063, by decide⟩,⟨28064, by decide⟩,⟨28065, by decide⟩,⟨28066, by decide⟩,⟨28067, by decide⟩,⟨28068, by decide⟩,⟨28069, by decide⟩,⟨28070, by decide⟩,⟨28071, by decide⟩,⟨28072, by decide⟩]
def part4 : List (Fin 77381) := [⟨28073, by decide⟩,⟨28074, by decide⟩,⟨28075, by decide⟩,⟨28076, by decide⟩,⟨28077, by decide⟩,⟨28078, by decide⟩,⟨28079, by decide⟩,⟨28080, by decide⟩,⟨28081, by decide⟩,⟨28082, by decide⟩,⟨28083, by decide⟩,⟨28084, by decide⟩,⟨28085, by decide⟩,⟨28086, by decide⟩,⟨28087, by decide⟩,⟨28088, by decide⟩]
def part5 : List (Fin 77381) := [⟨28089, by decide⟩,⟨28090, by decide⟩,⟨28091, by decide⟩,⟨28092, by decide⟩,⟨28093, by decide⟩,⟨28094, by decide⟩,⟨28095, by decide⟩,⟨28096, by decide⟩,⟨28097, by decide⟩,⟨28098, by decide⟩,⟨28099, by decide⟩,⟨28100, by decide⟩,⟨28101, by decide⟩,⟨28102, by decide⟩,⟨28103, by decide⟩,⟨28104, by decide⟩]
def part6 : List (Fin 77381) := [⟨28105, by decide⟩,⟨28106, by decide⟩,⟨28107, by decide⟩,⟨28108, by decide⟩,⟨28109, by decide⟩,⟨28110, by decide⟩,⟨28111, by decide⟩,⟨28112, by decide⟩,⟨28113, by decide⟩,⟨28114, by decide⟩,⟨28115, by decide⟩,⟨28116, by decide⟩,⟨28117, by decide⟩,⟨28118, by decide⟩,⟨28119, by decide⟩,⟨28120, by decide⟩]
def part7 : List (Fin 77381) := [⟨28121, by decide⟩,⟨28122, by decide⟩,⟨28123, by decide⟩,⟨28124, by decide⟩,⟨28125, by decide⟩,⟨28126, by decide⟩,⟨28127, by decide⟩,⟨28128, by decide⟩,⟨28129, by decide⟩,⟨28130, by decide⟩,⟨28131, by decide⟩,⟨28132, by decide⟩,⟨28133, by decide⟩,⟨28134, by decide⟩,⟨28135, by decide⟩,⟨28136, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 28009 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 28009 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_28009
