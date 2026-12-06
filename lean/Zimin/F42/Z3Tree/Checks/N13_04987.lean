import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_04987`: IDs 4987 … 5114

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 4987 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_04987
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨4987, by decide⟩,⟨4988, by decide⟩,⟨4989, by decide⟩,⟨4990, by decide⟩,⟨4991, by decide⟩,⟨4992, by decide⟩,⟨4993, by decide⟩,⟨4994, by decide⟩,⟨4995, by decide⟩,⟨4996, by decide⟩,⟨4997, by decide⟩,⟨4998, by decide⟩,⟨4999, by decide⟩,⟨5000, by decide⟩,⟨5001, by decide⟩,⟨5002, by decide⟩]
def part1 : List (Fin 77381) := [⟨5003, by decide⟩,⟨5004, by decide⟩,⟨5005, by decide⟩,⟨5006, by decide⟩,⟨5007, by decide⟩,⟨5008, by decide⟩,⟨5009, by decide⟩,⟨5010, by decide⟩,⟨5011, by decide⟩,⟨5012, by decide⟩,⟨5013, by decide⟩,⟨5014, by decide⟩,⟨5015, by decide⟩,⟨5016, by decide⟩,⟨5017, by decide⟩,⟨5018, by decide⟩]
def part2 : List (Fin 77381) := [⟨5019, by decide⟩,⟨5020, by decide⟩,⟨5021, by decide⟩,⟨5022, by decide⟩,⟨5023, by decide⟩,⟨5024, by decide⟩,⟨5025, by decide⟩,⟨5026, by decide⟩,⟨5027, by decide⟩,⟨5028, by decide⟩,⟨5029, by decide⟩,⟨5030, by decide⟩,⟨5031, by decide⟩,⟨5032, by decide⟩,⟨5033, by decide⟩,⟨5034, by decide⟩]
def part3 : List (Fin 77381) := [⟨5035, by decide⟩,⟨5036, by decide⟩,⟨5037, by decide⟩,⟨5038, by decide⟩,⟨5039, by decide⟩,⟨5040, by decide⟩,⟨5041, by decide⟩,⟨5042, by decide⟩,⟨5043, by decide⟩,⟨5044, by decide⟩,⟨5045, by decide⟩,⟨5046, by decide⟩,⟨5047, by decide⟩,⟨5048, by decide⟩,⟨5049, by decide⟩,⟨5050, by decide⟩]
def part4 : List (Fin 77381) := [⟨5051, by decide⟩,⟨5052, by decide⟩,⟨5053, by decide⟩,⟨5054, by decide⟩,⟨5055, by decide⟩,⟨5056, by decide⟩,⟨5057, by decide⟩,⟨5058, by decide⟩,⟨5059, by decide⟩,⟨5060, by decide⟩,⟨5061, by decide⟩,⟨5062, by decide⟩,⟨5063, by decide⟩,⟨5064, by decide⟩,⟨5065, by decide⟩,⟨5066, by decide⟩]
def part5 : List (Fin 77381) := [⟨5067, by decide⟩,⟨5068, by decide⟩,⟨5069, by decide⟩,⟨5070, by decide⟩,⟨5071, by decide⟩,⟨5072, by decide⟩,⟨5073, by decide⟩,⟨5074, by decide⟩,⟨5075, by decide⟩,⟨5076, by decide⟩,⟨5077, by decide⟩,⟨5078, by decide⟩,⟨5079, by decide⟩,⟨5080, by decide⟩,⟨5081, by decide⟩,⟨5082, by decide⟩]
def part6 : List (Fin 77381) := [⟨5083, by decide⟩,⟨5084, by decide⟩,⟨5085, by decide⟩,⟨5086, by decide⟩,⟨5087, by decide⟩,⟨5088, by decide⟩,⟨5089, by decide⟩,⟨5090, by decide⟩,⟨5091, by decide⟩,⟨5092, by decide⟩,⟨5093, by decide⟩,⟨5094, by decide⟩,⟨5095, by decide⟩,⟨5096, by decide⟩,⟨5097, by decide⟩,⟨5098, by decide⟩]
def part7 : List (Fin 77381) := [⟨5099, by decide⟩,⟨5100, by decide⟩,⟨5101, by decide⟩,⟨5102, by decide⟩,⟨5103, by decide⟩,⟨5104, by decide⟩,⟨5105, by decide⟩,⟨5106, by decide⟩,⟨5107, by decide⟩,⟨5108, by decide⟩,⟨5109, by decide⟩,⟨5110, by decide⟩,⟨5111, by decide⟩,⟨5112, by decide⟩,⟨5113, by decide⟩,⟨5114, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 4987 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 4987 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_04987
