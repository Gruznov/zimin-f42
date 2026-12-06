import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_50003`: IDs 50003 … 50130

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 50003 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_50003
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨50003, by decide⟩,⟨50004, by decide⟩,⟨50005, by decide⟩,⟨50006, by decide⟩,⟨50007, by decide⟩,⟨50008, by decide⟩,⟨50009, by decide⟩,⟨50010, by decide⟩,⟨50011, by decide⟩,⟨50012, by decide⟩,⟨50013, by decide⟩,⟨50014, by decide⟩,⟨50015, by decide⟩,⟨50016, by decide⟩,⟨50017, by decide⟩,⟨50018, by decide⟩]
def part1 : List (Fin 77381) := [⟨50019, by decide⟩,⟨50020, by decide⟩,⟨50021, by decide⟩,⟨50022, by decide⟩,⟨50023, by decide⟩,⟨50024, by decide⟩,⟨50025, by decide⟩,⟨50026, by decide⟩,⟨50027, by decide⟩,⟨50028, by decide⟩,⟨50029, by decide⟩,⟨50030, by decide⟩,⟨50031, by decide⟩,⟨50032, by decide⟩,⟨50033, by decide⟩,⟨50034, by decide⟩]
def part2 : List (Fin 77381) := [⟨50035, by decide⟩,⟨50036, by decide⟩,⟨50037, by decide⟩,⟨50038, by decide⟩,⟨50039, by decide⟩,⟨50040, by decide⟩,⟨50041, by decide⟩,⟨50042, by decide⟩,⟨50043, by decide⟩,⟨50044, by decide⟩,⟨50045, by decide⟩,⟨50046, by decide⟩,⟨50047, by decide⟩,⟨50048, by decide⟩,⟨50049, by decide⟩,⟨50050, by decide⟩]
def part3 : List (Fin 77381) := [⟨50051, by decide⟩,⟨50052, by decide⟩,⟨50053, by decide⟩,⟨50054, by decide⟩,⟨50055, by decide⟩,⟨50056, by decide⟩,⟨50057, by decide⟩,⟨50058, by decide⟩,⟨50059, by decide⟩,⟨50060, by decide⟩,⟨50061, by decide⟩,⟨50062, by decide⟩,⟨50063, by decide⟩,⟨50064, by decide⟩,⟨50065, by decide⟩,⟨50066, by decide⟩]
def part4 : List (Fin 77381) := [⟨50067, by decide⟩,⟨50068, by decide⟩,⟨50069, by decide⟩,⟨50070, by decide⟩,⟨50071, by decide⟩,⟨50072, by decide⟩,⟨50073, by decide⟩,⟨50074, by decide⟩,⟨50075, by decide⟩,⟨50076, by decide⟩,⟨50077, by decide⟩,⟨50078, by decide⟩,⟨50079, by decide⟩,⟨50080, by decide⟩,⟨50081, by decide⟩,⟨50082, by decide⟩]
def part5 : List (Fin 77381) := [⟨50083, by decide⟩,⟨50084, by decide⟩,⟨50085, by decide⟩,⟨50086, by decide⟩,⟨50087, by decide⟩,⟨50088, by decide⟩,⟨50089, by decide⟩,⟨50090, by decide⟩,⟨50091, by decide⟩,⟨50092, by decide⟩,⟨50093, by decide⟩,⟨50094, by decide⟩,⟨50095, by decide⟩,⟨50096, by decide⟩,⟨50097, by decide⟩,⟨50098, by decide⟩]
def part6 : List (Fin 77381) := [⟨50099, by decide⟩,⟨50100, by decide⟩,⟨50101, by decide⟩,⟨50102, by decide⟩,⟨50103, by decide⟩,⟨50104, by decide⟩,⟨50105, by decide⟩,⟨50106, by decide⟩,⟨50107, by decide⟩,⟨50108, by decide⟩,⟨50109, by decide⟩,⟨50110, by decide⟩,⟨50111, by decide⟩,⟨50112, by decide⟩,⟨50113, by decide⟩,⟨50114, by decide⟩]
def part7 : List (Fin 77381) := [⟨50115, by decide⟩,⟨50116, by decide⟩,⟨50117, by decide⟩,⟨50118, by decide⟩,⟨50119, by decide⟩,⟨50120, by decide⟩,⟨50121, by decide⟩,⟨50122, by decide⟩,⟨50123, by decide⟩,⟨50124, by decide⟩,⟨50125, by decide⟩,⟨50126, by decide⟩,⟨50127, by decide⟩,⟨50128, by decide⟩,⟨50129, by decide⟩,⟨50130, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 50003 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 50003 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_50003
