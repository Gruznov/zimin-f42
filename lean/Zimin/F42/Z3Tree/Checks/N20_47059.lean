import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_47059`: IDs 47059 … 47186

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 47059 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_47059
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨47059, by decide⟩,⟨47060, by decide⟩,⟨47061, by decide⟩,⟨47062, by decide⟩,⟨47063, by decide⟩,⟨47064, by decide⟩,⟨47065, by decide⟩,⟨47066, by decide⟩,⟨47067, by decide⟩,⟨47068, by decide⟩,⟨47069, by decide⟩,⟨47070, by decide⟩,⟨47071, by decide⟩,⟨47072, by decide⟩,⟨47073, by decide⟩,⟨47074, by decide⟩]
def part1 : List (Fin 77381) := [⟨47075, by decide⟩,⟨47076, by decide⟩,⟨47077, by decide⟩,⟨47078, by decide⟩,⟨47079, by decide⟩,⟨47080, by decide⟩,⟨47081, by decide⟩,⟨47082, by decide⟩,⟨47083, by decide⟩,⟨47084, by decide⟩,⟨47085, by decide⟩,⟨47086, by decide⟩,⟨47087, by decide⟩,⟨47088, by decide⟩,⟨47089, by decide⟩,⟨47090, by decide⟩]
def part2 : List (Fin 77381) := [⟨47091, by decide⟩,⟨47092, by decide⟩,⟨47093, by decide⟩,⟨47094, by decide⟩,⟨47095, by decide⟩,⟨47096, by decide⟩,⟨47097, by decide⟩,⟨47098, by decide⟩,⟨47099, by decide⟩,⟨47100, by decide⟩,⟨47101, by decide⟩,⟨47102, by decide⟩,⟨47103, by decide⟩,⟨47104, by decide⟩,⟨47105, by decide⟩,⟨47106, by decide⟩]
def part3 : List (Fin 77381) := [⟨47107, by decide⟩,⟨47108, by decide⟩,⟨47109, by decide⟩,⟨47110, by decide⟩,⟨47111, by decide⟩,⟨47112, by decide⟩,⟨47113, by decide⟩,⟨47114, by decide⟩,⟨47115, by decide⟩,⟨47116, by decide⟩,⟨47117, by decide⟩,⟨47118, by decide⟩,⟨47119, by decide⟩,⟨47120, by decide⟩,⟨47121, by decide⟩,⟨47122, by decide⟩]
def part4 : List (Fin 77381) := [⟨47123, by decide⟩,⟨47124, by decide⟩,⟨47125, by decide⟩,⟨47126, by decide⟩,⟨47127, by decide⟩,⟨47128, by decide⟩,⟨47129, by decide⟩,⟨47130, by decide⟩,⟨47131, by decide⟩,⟨47132, by decide⟩,⟨47133, by decide⟩,⟨47134, by decide⟩,⟨47135, by decide⟩,⟨47136, by decide⟩,⟨47137, by decide⟩,⟨47138, by decide⟩]
def part5 : List (Fin 77381) := [⟨47139, by decide⟩,⟨47140, by decide⟩,⟨47141, by decide⟩,⟨47142, by decide⟩,⟨47143, by decide⟩,⟨47144, by decide⟩,⟨47145, by decide⟩,⟨47146, by decide⟩,⟨47147, by decide⟩,⟨47148, by decide⟩,⟨47149, by decide⟩,⟨47150, by decide⟩,⟨47151, by decide⟩,⟨47152, by decide⟩,⟨47153, by decide⟩,⟨47154, by decide⟩]
def part6 : List (Fin 77381) := [⟨47155, by decide⟩,⟨47156, by decide⟩,⟨47157, by decide⟩,⟨47158, by decide⟩,⟨47159, by decide⟩,⟨47160, by decide⟩,⟨47161, by decide⟩,⟨47162, by decide⟩,⟨47163, by decide⟩,⟨47164, by decide⟩,⟨47165, by decide⟩,⟨47166, by decide⟩,⟨47167, by decide⟩,⟨47168, by decide⟩,⟨47169, by decide⟩,⟨47170, by decide⟩]
def part7 : List (Fin 77381) := [⟨47171, by decide⟩,⟨47172, by decide⟩,⟨47173, by decide⟩,⟨47174, by decide⟩,⟨47175, by decide⟩,⟨47176, by decide⟩,⟨47177, by decide⟩,⟨47178, by decide⟩,⟨47179, by decide⟩,⟨47180, by decide⟩,⟨47181, by decide⟩,⟨47182, by decide⟩,⟨47183, by decide⟩,⟨47184, by decide⟩,⟨47185, by decide⟩,⟨47186, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 47059 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 47059 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_47059
