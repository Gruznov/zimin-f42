import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_09007`: IDs 9007 … 9134

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 9007 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_09007
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨9007, by decide⟩,⟨9008, by decide⟩,⟨9009, by decide⟩,⟨9010, by decide⟩,⟨9011, by decide⟩,⟨9012, by decide⟩,⟨9013, by decide⟩,⟨9014, by decide⟩,⟨9015, by decide⟩,⟨9016, by decide⟩,⟨9017, by decide⟩,⟨9018, by decide⟩,⟨9019, by decide⟩,⟨9020, by decide⟩,⟨9021, by decide⟩,⟨9022, by decide⟩]
def part1 : List (Fin 77381) := [⟨9023, by decide⟩,⟨9024, by decide⟩,⟨9025, by decide⟩,⟨9026, by decide⟩,⟨9027, by decide⟩,⟨9028, by decide⟩,⟨9029, by decide⟩,⟨9030, by decide⟩,⟨9031, by decide⟩,⟨9032, by decide⟩,⟨9033, by decide⟩,⟨9034, by decide⟩,⟨9035, by decide⟩,⟨9036, by decide⟩,⟨9037, by decide⟩,⟨9038, by decide⟩]
def part2 : List (Fin 77381) := [⟨9039, by decide⟩,⟨9040, by decide⟩,⟨9041, by decide⟩,⟨9042, by decide⟩,⟨9043, by decide⟩,⟨9044, by decide⟩,⟨9045, by decide⟩,⟨9046, by decide⟩,⟨9047, by decide⟩,⟨9048, by decide⟩,⟨9049, by decide⟩,⟨9050, by decide⟩,⟨9051, by decide⟩,⟨9052, by decide⟩,⟨9053, by decide⟩,⟨9054, by decide⟩]
def part3 : List (Fin 77381) := [⟨9055, by decide⟩,⟨9056, by decide⟩,⟨9057, by decide⟩,⟨9058, by decide⟩,⟨9059, by decide⟩,⟨9060, by decide⟩,⟨9061, by decide⟩,⟨9062, by decide⟩,⟨9063, by decide⟩,⟨9064, by decide⟩,⟨9065, by decide⟩,⟨9066, by decide⟩,⟨9067, by decide⟩,⟨9068, by decide⟩,⟨9069, by decide⟩,⟨9070, by decide⟩]
def part4 : List (Fin 77381) := [⟨9071, by decide⟩,⟨9072, by decide⟩,⟨9073, by decide⟩,⟨9074, by decide⟩,⟨9075, by decide⟩,⟨9076, by decide⟩,⟨9077, by decide⟩,⟨9078, by decide⟩,⟨9079, by decide⟩,⟨9080, by decide⟩,⟨9081, by decide⟩,⟨9082, by decide⟩,⟨9083, by decide⟩,⟨9084, by decide⟩,⟨9085, by decide⟩,⟨9086, by decide⟩]
def part5 : List (Fin 77381) := [⟨9087, by decide⟩,⟨9088, by decide⟩,⟨9089, by decide⟩,⟨9090, by decide⟩,⟨9091, by decide⟩,⟨9092, by decide⟩,⟨9093, by decide⟩,⟨9094, by decide⟩,⟨9095, by decide⟩,⟨9096, by decide⟩,⟨9097, by decide⟩,⟨9098, by decide⟩,⟨9099, by decide⟩,⟨9100, by decide⟩,⟨9101, by decide⟩,⟨9102, by decide⟩]
def part6 : List (Fin 77381) := [⟨9103, by decide⟩,⟨9104, by decide⟩,⟨9105, by decide⟩,⟨9106, by decide⟩,⟨9107, by decide⟩,⟨9108, by decide⟩,⟨9109, by decide⟩,⟨9110, by decide⟩,⟨9111, by decide⟩,⟨9112, by decide⟩,⟨9113, by decide⟩,⟨9114, by decide⟩,⟨9115, by decide⟩,⟨9116, by decide⟩,⟨9117, by decide⟩,⟨9118, by decide⟩]
def part7 : List (Fin 77381) := [⟨9119, by decide⟩,⟨9120, by decide⟩,⟨9121, by decide⟩,⟨9122, by decide⟩,⟨9123, by decide⟩,⟨9124, by decide⟩,⟨9125, by decide⟩,⟨9126, by decide⟩,⟨9127, by decide⟩,⟨9128, by decide⟩,⟨9129, by decide⟩,⟨9130, by decide⟩,⟨9131, by decide⟩,⟨9132, by decide⟩,⟨9133, by decide⟩,⟨9134, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 9007 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 9007 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_09007
