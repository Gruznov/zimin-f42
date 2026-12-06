import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_35041`: IDs 35041 … 35168

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 35041 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_35041
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨35041, by decide⟩,⟨35042, by decide⟩,⟨35043, by decide⟩,⟨35044, by decide⟩,⟨35045, by decide⟩,⟨35046, by decide⟩,⟨35047, by decide⟩,⟨35048, by decide⟩,⟨35049, by decide⟩,⟨35050, by decide⟩,⟨35051, by decide⟩,⟨35052, by decide⟩,⟨35053, by decide⟩,⟨35054, by decide⟩,⟨35055, by decide⟩,⟨35056, by decide⟩]
def part1 : List (Fin 77381) := [⟨35057, by decide⟩,⟨35058, by decide⟩,⟨35059, by decide⟩,⟨35060, by decide⟩,⟨35061, by decide⟩,⟨35062, by decide⟩,⟨35063, by decide⟩,⟨35064, by decide⟩,⟨35065, by decide⟩,⟨35066, by decide⟩,⟨35067, by decide⟩,⟨35068, by decide⟩,⟨35069, by decide⟩,⟨35070, by decide⟩,⟨35071, by decide⟩,⟨35072, by decide⟩]
def part2 : List (Fin 77381) := [⟨35073, by decide⟩,⟨35074, by decide⟩,⟨35075, by decide⟩,⟨35076, by decide⟩,⟨35077, by decide⟩,⟨35078, by decide⟩,⟨35079, by decide⟩,⟨35080, by decide⟩,⟨35081, by decide⟩,⟨35082, by decide⟩,⟨35083, by decide⟩,⟨35084, by decide⟩,⟨35085, by decide⟩,⟨35086, by decide⟩,⟨35087, by decide⟩,⟨35088, by decide⟩]
def part3 : List (Fin 77381) := [⟨35089, by decide⟩,⟨35090, by decide⟩,⟨35091, by decide⟩,⟨35092, by decide⟩,⟨35093, by decide⟩,⟨35094, by decide⟩,⟨35095, by decide⟩,⟨35096, by decide⟩,⟨35097, by decide⟩,⟨35098, by decide⟩,⟨35099, by decide⟩,⟨35100, by decide⟩,⟨35101, by decide⟩,⟨35102, by decide⟩,⟨35103, by decide⟩,⟨35104, by decide⟩]
def part4 : List (Fin 77381) := [⟨35105, by decide⟩,⟨35106, by decide⟩,⟨35107, by decide⟩,⟨35108, by decide⟩,⟨35109, by decide⟩,⟨35110, by decide⟩,⟨35111, by decide⟩,⟨35112, by decide⟩,⟨35113, by decide⟩,⟨35114, by decide⟩,⟨35115, by decide⟩,⟨35116, by decide⟩,⟨35117, by decide⟩,⟨35118, by decide⟩,⟨35119, by decide⟩,⟨35120, by decide⟩]
def part5 : List (Fin 77381) := [⟨35121, by decide⟩,⟨35122, by decide⟩,⟨35123, by decide⟩,⟨35124, by decide⟩,⟨35125, by decide⟩,⟨35126, by decide⟩,⟨35127, by decide⟩,⟨35128, by decide⟩,⟨35129, by decide⟩,⟨35130, by decide⟩,⟨35131, by decide⟩,⟨35132, by decide⟩,⟨35133, by decide⟩,⟨35134, by decide⟩,⟨35135, by decide⟩,⟨35136, by decide⟩]
def part6 : List (Fin 77381) := [⟨35137, by decide⟩,⟨35138, by decide⟩,⟨35139, by decide⟩,⟨35140, by decide⟩,⟨35141, by decide⟩,⟨35142, by decide⟩,⟨35143, by decide⟩,⟨35144, by decide⟩,⟨35145, by decide⟩,⟨35146, by decide⟩,⟨35147, by decide⟩,⟨35148, by decide⟩,⟨35149, by decide⟩,⟨35150, by decide⟩,⟨35151, by decide⟩,⟨35152, by decide⟩]
def part7 : List (Fin 77381) := [⟨35153, by decide⟩,⟨35154, by decide⟩,⟨35155, by decide⟩,⟨35156, by decide⟩,⟨35157, by decide⟩,⟨35158, by decide⟩,⟨35159, by decide⟩,⟨35160, by decide⟩,⟨35161, by decide⟩,⟨35162, by decide⟩,⟨35163, by decide⟩,⟨35164, by decide⟩,⟨35165, by decide⟩,⟨35166, by decide⟩,⟨35167, by decide⟩,⟨35168, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 35041 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 35041 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_35041
