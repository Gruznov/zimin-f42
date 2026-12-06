import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_10031`: IDs 10031 … 10158

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 10031 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_10031
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨10031, by decide⟩,⟨10032, by decide⟩,⟨10033, by decide⟩,⟨10034, by decide⟩,⟨10035, by decide⟩,⟨10036, by decide⟩,⟨10037, by decide⟩,⟨10038, by decide⟩,⟨10039, by decide⟩,⟨10040, by decide⟩,⟨10041, by decide⟩,⟨10042, by decide⟩,⟨10043, by decide⟩,⟨10044, by decide⟩,⟨10045, by decide⟩,⟨10046, by decide⟩]
def part1 : List (Fin 77381) := [⟨10047, by decide⟩,⟨10048, by decide⟩,⟨10049, by decide⟩,⟨10050, by decide⟩,⟨10051, by decide⟩,⟨10052, by decide⟩,⟨10053, by decide⟩,⟨10054, by decide⟩,⟨10055, by decide⟩,⟨10056, by decide⟩,⟨10057, by decide⟩,⟨10058, by decide⟩,⟨10059, by decide⟩,⟨10060, by decide⟩,⟨10061, by decide⟩,⟨10062, by decide⟩]
def part2 : List (Fin 77381) := [⟨10063, by decide⟩,⟨10064, by decide⟩,⟨10065, by decide⟩,⟨10066, by decide⟩,⟨10067, by decide⟩,⟨10068, by decide⟩,⟨10069, by decide⟩,⟨10070, by decide⟩,⟨10071, by decide⟩,⟨10072, by decide⟩,⟨10073, by decide⟩,⟨10074, by decide⟩,⟨10075, by decide⟩,⟨10076, by decide⟩,⟨10077, by decide⟩,⟨10078, by decide⟩]
def part3 : List (Fin 77381) := [⟨10079, by decide⟩,⟨10080, by decide⟩,⟨10081, by decide⟩,⟨10082, by decide⟩,⟨10083, by decide⟩,⟨10084, by decide⟩,⟨10085, by decide⟩,⟨10086, by decide⟩,⟨10087, by decide⟩,⟨10088, by decide⟩,⟨10089, by decide⟩,⟨10090, by decide⟩,⟨10091, by decide⟩,⟨10092, by decide⟩,⟨10093, by decide⟩,⟨10094, by decide⟩]
def part4 : List (Fin 77381) := [⟨10095, by decide⟩,⟨10096, by decide⟩,⟨10097, by decide⟩,⟨10098, by decide⟩,⟨10099, by decide⟩,⟨10100, by decide⟩,⟨10101, by decide⟩,⟨10102, by decide⟩,⟨10103, by decide⟩,⟨10104, by decide⟩,⟨10105, by decide⟩,⟨10106, by decide⟩,⟨10107, by decide⟩,⟨10108, by decide⟩,⟨10109, by decide⟩,⟨10110, by decide⟩]
def part5 : List (Fin 77381) := [⟨10111, by decide⟩,⟨10112, by decide⟩,⟨10113, by decide⟩,⟨10114, by decide⟩,⟨10115, by decide⟩,⟨10116, by decide⟩,⟨10117, by decide⟩,⟨10118, by decide⟩,⟨10119, by decide⟩,⟨10120, by decide⟩,⟨10121, by decide⟩,⟨10122, by decide⟩,⟨10123, by decide⟩,⟨10124, by decide⟩,⟨10125, by decide⟩,⟨10126, by decide⟩]
def part6 : List (Fin 77381) := [⟨10127, by decide⟩,⟨10128, by decide⟩,⟨10129, by decide⟩,⟨10130, by decide⟩,⟨10131, by decide⟩,⟨10132, by decide⟩,⟨10133, by decide⟩,⟨10134, by decide⟩,⟨10135, by decide⟩,⟨10136, by decide⟩,⟨10137, by decide⟩,⟨10138, by decide⟩,⟨10139, by decide⟩,⟨10140, by decide⟩,⟨10141, by decide⟩,⟨10142, by decide⟩]
def part7 : List (Fin 77381) := [⟨10143, by decide⟩,⟨10144, by decide⟩,⟨10145, by decide⟩,⟨10146, by decide⟩,⟨10147, by decide⟩,⟨10148, by decide⟩,⟨10149, by decide⟩,⟨10150, by decide⟩,⟨10151, by decide⟩,⟨10152, by decide⟩,⟨10153, by decide⟩,⟨10154, by decide⟩,⟨10155, by decide⟩,⟨10156, by decide⟩,⟨10157, by decide⟩,⟨10158, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 10031 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 10031 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_10031
