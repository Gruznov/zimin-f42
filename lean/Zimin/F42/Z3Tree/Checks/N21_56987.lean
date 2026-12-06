import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_56987`: IDs 56987 … 57114

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 56987 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_56987
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨56987, by decide⟩,⟨56988, by decide⟩,⟨56989, by decide⟩,⟨56990, by decide⟩,⟨56991, by decide⟩,⟨56992, by decide⟩,⟨56993, by decide⟩,⟨56994, by decide⟩,⟨56995, by decide⟩,⟨56996, by decide⟩,⟨56997, by decide⟩,⟨56998, by decide⟩,⟨56999, by decide⟩,⟨57000, by decide⟩,⟨57001, by decide⟩,⟨57002, by decide⟩]
def part1 : List (Fin 77381) := [⟨57003, by decide⟩,⟨57004, by decide⟩,⟨57005, by decide⟩,⟨57006, by decide⟩,⟨57007, by decide⟩,⟨57008, by decide⟩,⟨57009, by decide⟩,⟨57010, by decide⟩,⟨57011, by decide⟩,⟨57012, by decide⟩,⟨57013, by decide⟩,⟨57014, by decide⟩,⟨57015, by decide⟩,⟨57016, by decide⟩,⟨57017, by decide⟩,⟨57018, by decide⟩]
def part2 : List (Fin 77381) := [⟨57019, by decide⟩,⟨57020, by decide⟩,⟨57021, by decide⟩,⟨57022, by decide⟩,⟨57023, by decide⟩,⟨57024, by decide⟩,⟨57025, by decide⟩,⟨57026, by decide⟩,⟨57027, by decide⟩,⟨57028, by decide⟩,⟨57029, by decide⟩,⟨57030, by decide⟩,⟨57031, by decide⟩,⟨57032, by decide⟩,⟨57033, by decide⟩,⟨57034, by decide⟩]
def part3 : List (Fin 77381) := [⟨57035, by decide⟩,⟨57036, by decide⟩,⟨57037, by decide⟩,⟨57038, by decide⟩,⟨57039, by decide⟩,⟨57040, by decide⟩,⟨57041, by decide⟩,⟨57042, by decide⟩,⟨57043, by decide⟩,⟨57044, by decide⟩,⟨57045, by decide⟩,⟨57046, by decide⟩,⟨57047, by decide⟩,⟨57048, by decide⟩,⟨57049, by decide⟩,⟨57050, by decide⟩]
def part4 : List (Fin 77381) := [⟨57051, by decide⟩,⟨57052, by decide⟩,⟨57053, by decide⟩,⟨57054, by decide⟩,⟨57055, by decide⟩,⟨57056, by decide⟩,⟨57057, by decide⟩,⟨57058, by decide⟩,⟨57059, by decide⟩,⟨57060, by decide⟩,⟨57061, by decide⟩,⟨57062, by decide⟩,⟨57063, by decide⟩,⟨57064, by decide⟩,⟨57065, by decide⟩,⟨57066, by decide⟩]
def part5 : List (Fin 77381) := [⟨57067, by decide⟩,⟨57068, by decide⟩,⟨57069, by decide⟩,⟨57070, by decide⟩,⟨57071, by decide⟩,⟨57072, by decide⟩,⟨57073, by decide⟩,⟨57074, by decide⟩,⟨57075, by decide⟩,⟨57076, by decide⟩,⟨57077, by decide⟩,⟨57078, by decide⟩,⟨57079, by decide⟩,⟨57080, by decide⟩,⟨57081, by decide⟩,⟨57082, by decide⟩]
def part6 : List (Fin 77381) := [⟨57083, by decide⟩,⟨57084, by decide⟩,⟨57085, by decide⟩,⟨57086, by decide⟩,⟨57087, by decide⟩,⟨57088, by decide⟩,⟨57089, by decide⟩,⟨57090, by decide⟩,⟨57091, by decide⟩,⟨57092, by decide⟩,⟨57093, by decide⟩,⟨57094, by decide⟩,⟨57095, by decide⟩,⟨57096, by decide⟩,⟨57097, by decide⟩,⟨57098, by decide⟩]
def part7 : List (Fin 77381) := [⟨57099, by decide⟩,⟨57100, by decide⟩,⟨57101, by decide⟩,⟨57102, by decide⟩,⟨57103, by decide⟩,⟨57104, by decide⟩,⟨57105, by decide⟩,⟨57106, by decide⟩,⟨57107, by decide⟩,⟨57108, by decide⟩,⟨57109, by decide⟩,⟨57110, by decide⟩,⟨57111, by decide⟩,⟨57112, by decide⟩,⟨57113, by decide⟩,⟨57114, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 56987 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 56987 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_56987
