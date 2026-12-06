import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_75933`: IDs 75933 … 76060

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 75933 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_75933
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨75933, by decide⟩,⟨75934, by decide⟩,⟨75935, by decide⟩,⟨75936, by decide⟩,⟨75937, by decide⟩,⟨75938, by decide⟩,⟨75939, by decide⟩,⟨75940, by decide⟩,⟨75941, by decide⟩,⟨75942, by decide⟩,⟨75943, by decide⟩,⟨75944, by decide⟩,⟨75945, by decide⟩,⟨75946, by decide⟩,⟨75947, by decide⟩,⟨75948, by decide⟩]
def part1 : List (Fin 77381) := [⟨75949, by decide⟩,⟨75950, by decide⟩,⟨75951, by decide⟩,⟨75952, by decide⟩,⟨75953, by decide⟩,⟨75954, by decide⟩,⟨75955, by decide⟩,⟨75956, by decide⟩,⟨75957, by decide⟩,⟨75958, by decide⟩,⟨75959, by decide⟩,⟨75960, by decide⟩,⟨75961, by decide⟩,⟨75962, by decide⟩,⟨75963, by decide⟩,⟨75964, by decide⟩]
def part2 : List (Fin 77381) := [⟨75965, by decide⟩,⟨75966, by decide⟩,⟨75967, by decide⟩,⟨75968, by decide⟩,⟨75969, by decide⟩,⟨75970, by decide⟩,⟨75971, by decide⟩,⟨75972, by decide⟩,⟨75973, by decide⟩,⟨75974, by decide⟩,⟨75975, by decide⟩,⟨75976, by decide⟩,⟨75977, by decide⟩,⟨75978, by decide⟩,⟨75979, by decide⟩,⟨75980, by decide⟩]
def part3 : List (Fin 77381) := [⟨75981, by decide⟩,⟨75982, by decide⟩,⟨75983, by decide⟩,⟨75984, by decide⟩,⟨75985, by decide⟩,⟨75986, by decide⟩,⟨75987, by decide⟩,⟨75988, by decide⟩,⟨75989, by decide⟩,⟨75990, by decide⟩,⟨75991, by decide⟩,⟨75992, by decide⟩,⟨75993, by decide⟩,⟨75994, by decide⟩,⟨75995, by decide⟩,⟨75996, by decide⟩]
def part4 : List (Fin 77381) := [⟨75997, by decide⟩,⟨75998, by decide⟩,⟨75999, by decide⟩,⟨76000, by decide⟩,⟨76001, by decide⟩,⟨76002, by decide⟩,⟨76003, by decide⟩,⟨76004, by decide⟩,⟨76005, by decide⟩,⟨76006, by decide⟩,⟨76007, by decide⟩,⟨76008, by decide⟩,⟨76009, by decide⟩,⟨76010, by decide⟩,⟨76011, by decide⟩,⟨76012, by decide⟩]
def part5 : List (Fin 77381) := [⟨76013, by decide⟩,⟨76014, by decide⟩,⟨76015, by decide⟩,⟨76016, by decide⟩,⟨76017, by decide⟩,⟨76018, by decide⟩,⟨76019, by decide⟩,⟨76020, by decide⟩,⟨76021, by decide⟩,⟨76022, by decide⟩,⟨76023, by decide⟩,⟨76024, by decide⟩,⟨76025, by decide⟩,⟨76026, by decide⟩,⟨76027, by decide⟩,⟨76028, by decide⟩]
def part6 : List (Fin 77381) := [⟨76029, by decide⟩,⟨76030, by decide⟩,⟨76031, by decide⟩,⟨76032, by decide⟩,⟨76033, by decide⟩,⟨76034, by decide⟩,⟨76035, by decide⟩,⟨76036, by decide⟩,⟨76037, by decide⟩,⟨76038, by decide⟩,⟨76039, by decide⟩,⟨76040, by decide⟩,⟨76041, by decide⟩,⟨76042, by decide⟩,⟨76043, by decide⟩,⟨76044, by decide⟩]
def part7 : List (Fin 77381) := [⟨76045, by decide⟩,⟨76046, by decide⟩,⟨76047, by decide⟩,⟨76048, by decide⟩,⟨76049, by decide⟩,⟨76050, by decide⟩,⟨76051, by decide⟩,⟨76052, by decide⟩,⟨76053, by decide⟩,⟨76054, by decide⟩,⟨76055, by decide⟩,⟨76056, by decide⟩,⟨76057, by decide⟩,⟨76058, by decide⟩,⟨76059, by decide⟩,⟨76060, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 75933 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 75933 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_75933
