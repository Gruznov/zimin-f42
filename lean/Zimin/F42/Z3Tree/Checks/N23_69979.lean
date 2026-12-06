import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_69979`: IDs 69979 … 70106

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 69979 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_69979
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨69979, by decide⟩,⟨69980, by decide⟩,⟨69981, by decide⟩,⟨69982, by decide⟩,⟨69983, by decide⟩,⟨69984, by decide⟩,⟨69985, by decide⟩,⟨69986, by decide⟩,⟨69987, by decide⟩,⟨69988, by decide⟩,⟨69989, by decide⟩,⟨69990, by decide⟩,⟨69991, by decide⟩,⟨69992, by decide⟩,⟨69993, by decide⟩,⟨69994, by decide⟩]
def part1 : List (Fin 77381) := [⟨69995, by decide⟩,⟨69996, by decide⟩,⟨69997, by decide⟩,⟨69998, by decide⟩,⟨69999, by decide⟩,⟨70000, by decide⟩,⟨70001, by decide⟩,⟨70002, by decide⟩,⟨70003, by decide⟩,⟨70004, by decide⟩,⟨70005, by decide⟩,⟨70006, by decide⟩,⟨70007, by decide⟩,⟨70008, by decide⟩,⟨70009, by decide⟩,⟨70010, by decide⟩]
def part2 : List (Fin 77381) := [⟨70011, by decide⟩,⟨70012, by decide⟩,⟨70013, by decide⟩,⟨70014, by decide⟩,⟨70015, by decide⟩,⟨70016, by decide⟩,⟨70017, by decide⟩,⟨70018, by decide⟩,⟨70019, by decide⟩,⟨70020, by decide⟩,⟨70021, by decide⟩,⟨70022, by decide⟩,⟨70023, by decide⟩,⟨70024, by decide⟩,⟨70025, by decide⟩,⟨70026, by decide⟩]
def part3 : List (Fin 77381) := [⟨70027, by decide⟩,⟨70028, by decide⟩,⟨70029, by decide⟩,⟨70030, by decide⟩,⟨70031, by decide⟩,⟨70032, by decide⟩,⟨70033, by decide⟩,⟨70034, by decide⟩,⟨70035, by decide⟩,⟨70036, by decide⟩,⟨70037, by decide⟩,⟨70038, by decide⟩,⟨70039, by decide⟩,⟨70040, by decide⟩,⟨70041, by decide⟩,⟨70042, by decide⟩]
def part4 : List (Fin 77381) := [⟨70043, by decide⟩,⟨70044, by decide⟩,⟨70045, by decide⟩,⟨70046, by decide⟩,⟨70047, by decide⟩,⟨70048, by decide⟩,⟨70049, by decide⟩,⟨70050, by decide⟩,⟨70051, by decide⟩,⟨70052, by decide⟩,⟨70053, by decide⟩,⟨70054, by decide⟩,⟨70055, by decide⟩,⟨70056, by decide⟩,⟨70057, by decide⟩,⟨70058, by decide⟩]
def part5 : List (Fin 77381) := [⟨70059, by decide⟩,⟨70060, by decide⟩,⟨70061, by decide⟩,⟨70062, by decide⟩,⟨70063, by decide⟩,⟨70064, by decide⟩,⟨70065, by decide⟩,⟨70066, by decide⟩,⟨70067, by decide⟩,⟨70068, by decide⟩,⟨70069, by decide⟩,⟨70070, by decide⟩,⟨70071, by decide⟩,⟨70072, by decide⟩,⟨70073, by decide⟩,⟨70074, by decide⟩]
def part6 : List (Fin 77381) := [⟨70075, by decide⟩,⟨70076, by decide⟩,⟨70077, by decide⟩,⟨70078, by decide⟩,⟨70079, by decide⟩,⟨70080, by decide⟩,⟨70081, by decide⟩,⟨70082, by decide⟩,⟨70083, by decide⟩,⟨70084, by decide⟩,⟨70085, by decide⟩,⟨70086, by decide⟩,⟨70087, by decide⟩,⟨70088, by decide⟩,⟨70089, by decide⟩,⟨70090, by decide⟩]
def part7 : List (Fin 77381) := [⟨70091, by decide⟩,⟨70092, by decide⟩,⟨70093, by decide⟩,⟨70094, by decide⟩,⟨70095, by decide⟩,⟨70096, by decide⟩,⟨70097, by decide⟩,⟨70098, by decide⟩,⟨70099, by decide⟩,⟨70100, by decide⟩,⟨70101, by decide⟩,⟨70102, by decide⟩,⟨70103, by decide⟩,⟨70104, by decide⟩,⟨70105, by decide⟩,⟨70106, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 69979 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 69979 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_69979
