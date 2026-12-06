import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_42019`: IDs 42019 … 42146

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 42019 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_42019
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨42019, by decide⟩,⟨42020, by decide⟩,⟨42021, by decide⟩,⟨42022, by decide⟩,⟨42023, by decide⟩,⟨42024, by decide⟩,⟨42025, by decide⟩,⟨42026, by decide⟩,⟨42027, by decide⟩,⟨42028, by decide⟩,⟨42029, by decide⟩,⟨42030, by decide⟩,⟨42031, by decide⟩,⟨42032, by decide⟩,⟨42033, by decide⟩,⟨42034, by decide⟩]
def part1 : List (Fin 77381) := [⟨42035, by decide⟩,⟨42036, by decide⟩,⟨42037, by decide⟩,⟨42038, by decide⟩,⟨42039, by decide⟩,⟨42040, by decide⟩,⟨42041, by decide⟩,⟨42042, by decide⟩,⟨42043, by decide⟩,⟨42044, by decide⟩,⟨42045, by decide⟩,⟨42046, by decide⟩,⟨42047, by decide⟩,⟨42048, by decide⟩,⟨42049, by decide⟩,⟨42050, by decide⟩]
def part2 : List (Fin 77381) := [⟨42051, by decide⟩,⟨42052, by decide⟩,⟨42053, by decide⟩,⟨42054, by decide⟩,⟨42055, by decide⟩,⟨42056, by decide⟩,⟨42057, by decide⟩,⟨42058, by decide⟩,⟨42059, by decide⟩,⟨42060, by decide⟩,⟨42061, by decide⟩,⟨42062, by decide⟩,⟨42063, by decide⟩,⟨42064, by decide⟩,⟨42065, by decide⟩,⟨42066, by decide⟩]
def part3 : List (Fin 77381) := [⟨42067, by decide⟩,⟨42068, by decide⟩,⟨42069, by decide⟩,⟨42070, by decide⟩,⟨42071, by decide⟩,⟨42072, by decide⟩,⟨42073, by decide⟩,⟨42074, by decide⟩,⟨42075, by decide⟩,⟨42076, by decide⟩,⟨42077, by decide⟩,⟨42078, by decide⟩,⟨42079, by decide⟩,⟨42080, by decide⟩,⟨42081, by decide⟩,⟨42082, by decide⟩]
def part4 : List (Fin 77381) := [⟨42083, by decide⟩,⟨42084, by decide⟩,⟨42085, by decide⟩,⟨42086, by decide⟩,⟨42087, by decide⟩,⟨42088, by decide⟩,⟨42089, by decide⟩,⟨42090, by decide⟩,⟨42091, by decide⟩,⟨42092, by decide⟩,⟨42093, by decide⟩,⟨42094, by decide⟩,⟨42095, by decide⟩,⟨42096, by decide⟩,⟨42097, by decide⟩,⟨42098, by decide⟩]
def part5 : List (Fin 77381) := [⟨42099, by decide⟩,⟨42100, by decide⟩,⟨42101, by decide⟩,⟨42102, by decide⟩,⟨42103, by decide⟩,⟨42104, by decide⟩,⟨42105, by decide⟩,⟨42106, by decide⟩,⟨42107, by decide⟩,⟨42108, by decide⟩,⟨42109, by decide⟩,⟨42110, by decide⟩,⟨42111, by decide⟩,⟨42112, by decide⟩,⟨42113, by decide⟩,⟨42114, by decide⟩]
def part6 : List (Fin 77381) := [⟨42115, by decide⟩,⟨42116, by decide⟩,⟨42117, by decide⟩,⟨42118, by decide⟩,⟨42119, by decide⟩,⟨42120, by decide⟩,⟨42121, by decide⟩,⟨42122, by decide⟩,⟨42123, by decide⟩,⟨42124, by decide⟩,⟨42125, by decide⟩,⟨42126, by decide⟩,⟨42127, by decide⟩,⟨42128, by decide⟩,⟨42129, by decide⟩,⟨42130, by decide⟩]
def part7 : List (Fin 77381) := [⟨42131, by decide⟩,⟨42132, by decide⟩,⟨42133, by decide⟩,⟨42134, by decide⟩,⟨42135, by decide⟩,⟨42136, by decide⟩,⟨42137, by decide⟩,⟨42138, by decide⟩,⟨42139, by decide⟩,⟨42140, by decide⟩,⟨42141, by decide⟩,⟨42142, by decide⟩,⟨42143, by decide⟩,⟨42144, by decide⟩,⟨42145, by decide⟩,⟨42146, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 42019 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 42019 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_42019
