import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_38947`: IDs 38947 … 39074

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 38947 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_38947
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨38947, by decide⟩,⟨38948, by decide⟩,⟨38949, by decide⟩,⟨38950, by decide⟩,⟨38951, by decide⟩,⟨38952, by decide⟩,⟨38953, by decide⟩,⟨38954, by decide⟩,⟨38955, by decide⟩,⟨38956, by decide⟩,⟨38957, by decide⟩,⟨38958, by decide⟩,⟨38959, by decide⟩,⟨38960, by decide⟩,⟨38961, by decide⟩,⟨38962, by decide⟩]
def part1 : List (Fin 77381) := [⟨38963, by decide⟩,⟨38964, by decide⟩,⟨38965, by decide⟩,⟨38966, by decide⟩,⟨38967, by decide⟩,⟨38968, by decide⟩,⟨38969, by decide⟩,⟨38970, by decide⟩,⟨38971, by decide⟩,⟨38972, by decide⟩,⟨38973, by decide⟩,⟨38974, by decide⟩,⟨38975, by decide⟩,⟨38976, by decide⟩,⟨38977, by decide⟩,⟨38978, by decide⟩]
def part2 : List (Fin 77381) := [⟨38979, by decide⟩,⟨38980, by decide⟩,⟨38981, by decide⟩,⟨38982, by decide⟩,⟨38983, by decide⟩,⟨38984, by decide⟩,⟨38985, by decide⟩,⟨38986, by decide⟩,⟨38987, by decide⟩,⟨38988, by decide⟩,⟨38989, by decide⟩,⟨38990, by decide⟩,⟨38991, by decide⟩,⟨38992, by decide⟩,⟨38993, by decide⟩,⟨38994, by decide⟩]
def part3 : List (Fin 77381) := [⟨38995, by decide⟩,⟨38996, by decide⟩,⟨38997, by decide⟩,⟨38998, by decide⟩,⟨38999, by decide⟩,⟨39000, by decide⟩,⟨39001, by decide⟩,⟨39002, by decide⟩,⟨39003, by decide⟩,⟨39004, by decide⟩,⟨39005, by decide⟩,⟨39006, by decide⟩,⟨39007, by decide⟩,⟨39008, by decide⟩,⟨39009, by decide⟩,⟨39010, by decide⟩]
def part4 : List (Fin 77381) := [⟨39011, by decide⟩,⟨39012, by decide⟩,⟨39013, by decide⟩,⟨39014, by decide⟩,⟨39015, by decide⟩,⟨39016, by decide⟩,⟨39017, by decide⟩,⟨39018, by decide⟩,⟨39019, by decide⟩,⟨39020, by decide⟩,⟨39021, by decide⟩,⟨39022, by decide⟩,⟨39023, by decide⟩,⟨39024, by decide⟩,⟨39025, by decide⟩,⟨39026, by decide⟩]
def part5 : List (Fin 77381) := [⟨39027, by decide⟩,⟨39028, by decide⟩,⟨39029, by decide⟩,⟨39030, by decide⟩,⟨39031, by decide⟩,⟨39032, by decide⟩,⟨39033, by decide⟩,⟨39034, by decide⟩,⟨39035, by decide⟩,⟨39036, by decide⟩,⟨39037, by decide⟩,⟨39038, by decide⟩,⟨39039, by decide⟩,⟨39040, by decide⟩,⟨39041, by decide⟩,⟨39042, by decide⟩]
def part6 : List (Fin 77381) := [⟨39043, by decide⟩,⟨39044, by decide⟩,⟨39045, by decide⟩,⟨39046, by decide⟩,⟨39047, by decide⟩,⟨39048, by decide⟩,⟨39049, by decide⟩,⟨39050, by decide⟩,⟨39051, by decide⟩,⟨39052, by decide⟩,⟨39053, by decide⟩,⟨39054, by decide⟩,⟨39055, by decide⟩,⟨39056, by decide⟩,⟨39057, by decide⟩,⟨39058, by decide⟩]
def part7 : List (Fin 77381) := [⟨39059, by decide⟩,⟨39060, by decide⟩,⟨39061, by decide⟩,⟨39062, by decide⟩,⟨39063, by decide⟩,⟨39064, by decide⟩,⟨39065, by decide⟩,⟨39066, by decide⟩,⟨39067, by decide⟩,⟨39068, by decide⟩,⟨39069, by decide⟩,⟨39070, by decide⟩,⟨39071, by decide⟩,⟨39072, by decide⟩,⟨39073, by decide⟩,⟨39074, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 38947 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 38947 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_38947
