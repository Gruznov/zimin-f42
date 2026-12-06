import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_17035`: IDs 17035 … 17162

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 17035 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_17035
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨17035, by decide⟩,⟨17036, by decide⟩,⟨17037, by decide⟩,⟨17038, by decide⟩,⟨17039, by decide⟩,⟨17040, by decide⟩,⟨17041, by decide⟩,⟨17042, by decide⟩,⟨17043, by decide⟩,⟨17044, by decide⟩,⟨17045, by decide⟩,⟨17046, by decide⟩,⟨17047, by decide⟩,⟨17048, by decide⟩,⟨17049, by decide⟩,⟨17050, by decide⟩]
def part1 : List (Fin 77381) := [⟨17051, by decide⟩,⟨17052, by decide⟩,⟨17053, by decide⟩,⟨17054, by decide⟩,⟨17055, by decide⟩,⟨17056, by decide⟩,⟨17057, by decide⟩,⟨17058, by decide⟩,⟨17059, by decide⟩,⟨17060, by decide⟩,⟨17061, by decide⟩,⟨17062, by decide⟩,⟨17063, by decide⟩,⟨17064, by decide⟩,⟨17065, by decide⟩,⟨17066, by decide⟩]
def part2 : List (Fin 77381) := [⟨17067, by decide⟩,⟨17068, by decide⟩,⟨17069, by decide⟩,⟨17070, by decide⟩,⟨17071, by decide⟩,⟨17072, by decide⟩,⟨17073, by decide⟩,⟨17074, by decide⟩,⟨17075, by decide⟩,⟨17076, by decide⟩,⟨17077, by decide⟩,⟨17078, by decide⟩,⟨17079, by decide⟩,⟨17080, by decide⟩,⟨17081, by decide⟩,⟨17082, by decide⟩]
def part3 : List (Fin 77381) := [⟨17083, by decide⟩,⟨17084, by decide⟩,⟨17085, by decide⟩,⟨17086, by decide⟩,⟨17087, by decide⟩,⟨17088, by decide⟩,⟨17089, by decide⟩,⟨17090, by decide⟩,⟨17091, by decide⟩,⟨17092, by decide⟩,⟨17093, by decide⟩,⟨17094, by decide⟩,⟨17095, by decide⟩,⟨17096, by decide⟩,⟨17097, by decide⟩,⟨17098, by decide⟩]
def part4 : List (Fin 77381) := [⟨17099, by decide⟩,⟨17100, by decide⟩,⟨17101, by decide⟩,⟨17102, by decide⟩,⟨17103, by decide⟩,⟨17104, by decide⟩,⟨17105, by decide⟩,⟨17106, by decide⟩,⟨17107, by decide⟩,⟨17108, by decide⟩,⟨17109, by decide⟩,⟨17110, by decide⟩,⟨17111, by decide⟩,⟨17112, by decide⟩,⟨17113, by decide⟩,⟨17114, by decide⟩]
def part5 : List (Fin 77381) := [⟨17115, by decide⟩,⟨17116, by decide⟩,⟨17117, by decide⟩,⟨17118, by decide⟩,⟨17119, by decide⟩,⟨17120, by decide⟩,⟨17121, by decide⟩,⟨17122, by decide⟩,⟨17123, by decide⟩,⟨17124, by decide⟩,⟨17125, by decide⟩,⟨17126, by decide⟩,⟨17127, by decide⟩,⟨17128, by decide⟩,⟨17129, by decide⟩,⟨17130, by decide⟩]
def part6 : List (Fin 77381) := [⟨17131, by decide⟩,⟨17132, by decide⟩,⟨17133, by decide⟩,⟨17134, by decide⟩,⟨17135, by decide⟩,⟨17136, by decide⟩,⟨17137, by decide⟩,⟨17138, by decide⟩,⟨17139, by decide⟩,⟨17140, by decide⟩,⟨17141, by decide⟩,⟨17142, by decide⟩,⟨17143, by decide⟩,⟨17144, by decide⟩,⟨17145, by decide⟩,⟨17146, by decide⟩]
def part7 : List (Fin 77381) := [⟨17147, by decide⟩,⟨17148, by decide⟩,⟨17149, by decide⟩,⟨17150, by decide⟩,⟨17151, by decide⟩,⟨17152, by decide⟩,⟨17153, by decide⟩,⟨17154, by decide⟩,⟨17155, by decide⟩,⟨17156, by decide⟩,⟨17157, by decide⟩,⟨17158, by decide⟩,⟨17159, by decide⟩,⟨17160, by decide⟩,⟨17161, by decide⟩,⟨17162, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 17035 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 17035 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_17035
