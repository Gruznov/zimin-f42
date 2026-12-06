import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_75037`: IDs 75037 … 75164

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 75037 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_75037
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨75037, by decide⟩,⟨75038, by decide⟩,⟨75039, by decide⟩,⟨75040, by decide⟩,⟨75041, by decide⟩,⟨75042, by decide⟩,⟨75043, by decide⟩,⟨75044, by decide⟩,⟨75045, by decide⟩,⟨75046, by decide⟩,⟨75047, by decide⟩,⟨75048, by decide⟩,⟨75049, by decide⟩,⟨75050, by decide⟩,⟨75051, by decide⟩,⟨75052, by decide⟩]
def part1 : List (Fin 77381) := [⟨75053, by decide⟩,⟨75054, by decide⟩,⟨75055, by decide⟩,⟨75056, by decide⟩,⟨75057, by decide⟩,⟨75058, by decide⟩,⟨75059, by decide⟩,⟨75060, by decide⟩,⟨75061, by decide⟩,⟨75062, by decide⟩,⟨75063, by decide⟩,⟨75064, by decide⟩,⟨75065, by decide⟩,⟨75066, by decide⟩,⟨75067, by decide⟩,⟨75068, by decide⟩]
def part2 : List (Fin 77381) := [⟨75069, by decide⟩,⟨75070, by decide⟩,⟨75071, by decide⟩,⟨75072, by decide⟩,⟨75073, by decide⟩,⟨75074, by decide⟩,⟨75075, by decide⟩,⟨75076, by decide⟩,⟨75077, by decide⟩,⟨75078, by decide⟩,⟨75079, by decide⟩,⟨75080, by decide⟩,⟨75081, by decide⟩,⟨75082, by decide⟩,⟨75083, by decide⟩,⟨75084, by decide⟩]
def part3 : List (Fin 77381) := [⟨75085, by decide⟩,⟨75086, by decide⟩,⟨75087, by decide⟩,⟨75088, by decide⟩,⟨75089, by decide⟩,⟨75090, by decide⟩,⟨75091, by decide⟩,⟨75092, by decide⟩,⟨75093, by decide⟩,⟨75094, by decide⟩,⟨75095, by decide⟩,⟨75096, by decide⟩,⟨75097, by decide⟩,⟨75098, by decide⟩,⟨75099, by decide⟩,⟨75100, by decide⟩]
def part4 : List (Fin 77381) := [⟨75101, by decide⟩,⟨75102, by decide⟩,⟨75103, by decide⟩,⟨75104, by decide⟩,⟨75105, by decide⟩,⟨75106, by decide⟩,⟨75107, by decide⟩,⟨75108, by decide⟩,⟨75109, by decide⟩,⟨75110, by decide⟩,⟨75111, by decide⟩,⟨75112, by decide⟩,⟨75113, by decide⟩,⟨75114, by decide⟩,⟨75115, by decide⟩,⟨75116, by decide⟩]
def part5 : List (Fin 77381) := [⟨75117, by decide⟩,⟨75118, by decide⟩,⟨75119, by decide⟩,⟨75120, by decide⟩,⟨75121, by decide⟩,⟨75122, by decide⟩,⟨75123, by decide⟩,⟨75124, by decide⟩,⟨75125, by decide⟩,⟨75126, by decide⟩,⟨75127, by decide⟩,⟨75128, by decide⟩,⟨75129, by decide⟩,⟨75130, by decide⟩,⟨75131, by decide⟩,⟨75132, by decide⟩]
def part6 : List (Fin 77381) := [⟨75133, by decide⟩,⟨75134, by decide⟩,⟨75135, by decide⟩,⟨75136, by decide⟩,⟨75137, by decide⟩,⟨75138, by decide⟩,⟨75139, by decide⟩,⟨75140, by decide⟩,⟨75141, by decide⟩,⟨75142, by decide⟩,⟨75143, by decide⟩,⟨75144, by decide⟩,⟨75145, by decide⟩,⟨75146, by decide⟩,⟨75147, by decide⟩,⟨75148, by decide⟩]
def part7 : List (Fin 77381) := [⟨75149, by decide⟩,⟨75150, by decide⟩,⟨75151, by decide⟩,⟨75152, by decide⟩,⟨75153, by decide⟩,⟨75154, by decide⟩,⟨75155, by decide⟩,⟨75156, by decide⟩,⟨75157, by decide⟩,⟨75158, by decide⟩,⟨75159, by decide⟩,⟨75160, by decide⟩,⟨75161, by decide⟩,⟨75162, by decide⟩,⟨75163, by decide⟩,⟨75164, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 75037 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 75037 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_75037
