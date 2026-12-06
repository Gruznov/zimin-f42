import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_11031`: IDs 11031 … 11158

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 11031 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_11031
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨11031, by decide⟩,⟨11032, by decide⟩,⟨11033, by decide⟩,⟨11034, by decide⟩,⟨11035, by decide⟩,⟨11036, by decide⟩,⟨11037, by decide⟩,⟨11038, by decide⟩,⟨11039, by decide⟩,⟨11040, by decide⟩,⟨11041, by decide⟩,⟨11042, by decide⟩,⟨11043, by decide⟩,⟨11044, by decide⟩,⟨11045, by decide⟩,⟨11046, by decide⟩]
def part1 : List (Fin 77381) := [⟨11047, by decide⟩,⟨11048, by decide⟩,⟨11049, by decide⟩,⟨11050, by decide⟩,⟨11051, by decide⟩,⟨11052, by decide⟩,⟨11053, by decide⟩,⟨11054, by decide⟩,⟨11055, by decide⟩,⟨11056, by decide⟩,⟨11057, by decide⟩,⟨11058, by decide⟩,⟨11059, by decide⟩,⟨11060, by decide⟩,⟨11061, by decide⟩,⟨11062, by decide⟩]
def part2 : List (Fin 77381) := [⟨11063, by decide⟩,⟨11064, by decide⟩,⟨11065, by decide⟩,⟨11066, by decide⟩,⟨11067, by decide⟩,⟨11068, by decide⟩,⟨11069, by decide⟩,⟨11070, by decide⟩,⟨11071, by decide⟩,⟨11072, by decide⟩,⟨11073, by decide⟩,⟨11074, by decide⟩,⟨11075, by decide⟩,⟨11076, by decide⟩,⟨11077, by decide⟩,⟨11078, by decide⟩]
def part3 : List (Fin 77381) := [⟨11079, by decide⟩,⟨11080, by decide⟩,⟨11081, by decide⟩,⟨11082, by decide⟩,⟨11083, by decide⟩,⟨11084, by decide⟩,⟨11085, by decide⟩,⟨11086, by decide⟩,⟨11087, by decide⟩,⟨11088, by decide⟩,⟨11089, by decide⟩,⟨11090, by decide⟩,⟨11091, by decide⟩,⟨11092, by decide⟩,⟨11093, by decide⟩,⟨11094, by decide⟩]
def part4 : List (Fin 77381) := [⟨11095, by decide⟩,⟨11096, by decide⟩,⟨11097, by decide⟩,⟨11098, by decide⟩,⟨11099, by decide⟩,⟨11100, by decide⟩,⟨11101, by decide⟩,⟨11102, by decide⟩,⟨11103, by decide⟩,⟨11104, by decide⟩,⟨11105, by decide⟩,⟨11106, by decide⟩,⟨11107, by decide⟩,⟨11108, by decide⟩,⟨11109, by decide⟩,⟨11110, by decide⟩]
def part5 : List (Fin 77381) := [⟨11111, by decide⟩,⟨11112, by decide⟩,⟨11113, by decide⟩,⟨11114, by decide⟩,⟨11115, by decide⟩,⟨11116, by decide⟩,⟨11117, by decide⟩,⟨11118, by decide⟩,⟨11119, by decide⟩,⟨11120, by decide⟩,⟨11121, by decide⟩,⟨11122, by decide⟩,⟨11123, by decide⟩,⟨11124, by decide⟩,⟨11125, by decide⟩,⟨11126, by decide⟩]
def part6 : List (Fin 77381) := [⟨11127, by decide⟩,⟨11128, by decide⟩,⟨11129, by decide⟩,⟨11130, by decide⟩,⟨11131, by decide⟩,⟨11132, by decide⟩,⟨11133, by decide⟩,⟨11134, by decide⟩,⟨11135, by decide⟩,⟨11136, by decide⟩,⟨11137, by decide⟩,⟨11138, by decide⟩,⟨11139, by decide⟩,⟨11140, by decide⟩,⟨11141, by decide⟩,⟨11142, by decide⟩]
def part7 : List (Fin 77381) := [⟨11143, by decide⟩,⟨11144, by decide⟩,⟨11145, by decide⟩,⟨11146, by decide⟩,⟨11147, by decide⟩,⟨11148, by decide⟩,⟨11149, by decide⟩,⟨11150, by decide⟩,⟨11151, by decide⟩,⟨11152, by decide⟩,⟨11153, by decide⟩,⟨11154, by decide⟩,⟨11155, by decide⟩,⟨11156, by decide⟩,⟨11157, by decide⟩,⟨11158, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 11031 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 11031 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_11031
