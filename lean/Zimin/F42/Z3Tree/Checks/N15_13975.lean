import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_13975`: IDs 13975 … 14102

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 13975 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_13975
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨13975, by decide⟩,⟨13976, by decide⟩,⟨13977, by decide⟩,⟨13978, by decide⟩,⟨13979, by decide⟩,⟨13980, by decide⟩,⟨13981, by decide⟩,⟨13982, by decide⟩,⟨13983, by decide⟩,⟨13984, by decide⟩,⟨13985, by decide⟩,⟨13986, by decide⟩,⟨13987, by decide⟩,⟨13988, by decide⟩,⟨13989, by decide⟩,⟨13990, by decide⟩]
def part1 : List (Fin 77381) := [⟨13991, by decide⟩,⟨13992, by decide⟩,⟨13993, by decide⟩,⟨13994, by decide⟩,⟨13995, by decide⟩,⟨13996, by decide⟩,⟨13997, by decide⟩,⟨13998, by decide⟩,⟨13999, by decide⟩,⟨14000, by decide⟩,⟨14001, by decide⟩,⟨14002, by decide⟩,⟨14003, by decide⟩,⟨14004, by decide⟩,⟨14005, by decide⟩,⟨14006, by decide⟩]
def part2 : List (Fin 77381) := [⟨14007, by decide⟩,⟨14008, by decide⟩,⟨14009, by decide⟩,⟨14010, by decide⟩,⟨14011, by decide⟩,⟨14012, by decide⟩,⟨14013, by decide⟩,⟨14014, by decide⟩,⟨14015, by decide⟩,⟨14016, by decide⟩,⟨14017, by decide⟩,⟨14018, by decide⟩,⟨14019, by decide⟩,⟨14020, by decide⟩,⟨14021, by decide⟩,⟨14022, by decide⟩]
def part3 : List (Fin 77381) := [⟨14023, by decide⟩,⟨14024, by decide⟩,⟨14025, by decide⟩,⟨14026, by decide⟩,⟨14027, by decide⟩,⟨14028, by decide⟩,⟨14029, by decide⟩,⟨14030, by decide⟩,⟨14031, by decide⟩,⟨14032, by decide⟩,⟨14033, by decide⟩,⟨14034, by decide⟩,⟨14035, by decide⟩,⟨14036, by decide⟩,⟨14037, by decide⟩,⟨14038, by decide⟩]
def part4 : List (Fin 77381) := [⟨14039, by decide⟩,⟨14040, by decide⟩,⟨14041, by decide⟩,⟨14042, by decide⟩,⟨14043, by decide⟩,⟨14044, by decide⟩,⟨14045, by decide⟩,⟨14046, by decide⟩,⟨14047, by decide⟩,⟨14048, by decide⟩,⟨14049, by decide⟩,⟨14050, by decide⟩,⟨14051, by decide⟩,⟨14052, by decide⟩,⟨14053, by decide⟩,⟨14054, by decide⟩]
def part5 : List (Fin 77381) := [⟨14055, by decide⟩,⟨14056, by decide⟩,⟨14057, by decide⟩,⟨14058, by decide⟩,⟨14059, by decide⟩,⟨14060, by decide⟩,⟨14061, by decide⟩,⟨14062, by decide⟩,⟨14063, by decide⟩,⟨14064, by decide⟩,⟨14065, by decide⟩,⟨14066, by decide⟩,⟨14067, by decide⟩,⟨14068, by decide⟩,⟨14069, by decide⟩,⟨14070, by decide⟩]
def part6 : List (Fin 77381) := [⟨14071, by decide⟩,⟨14072, by decide⟩,⟨14073, by decide⟩,⟨14074, by decide⟩,⟨14075, by decide⟩,⟨14076, by decide⟩,⟨14077, by decide⟩,⟨14078, by decide⟩,⟨14079, by decide⟩,⟨14080, by decide⟩,⟨14081, by decide⟩,⟨14082, by decide⟩,⟨14083, by decide⟩,⟨14084, by decide⟩,⟨14085, by decide⟩,⟨14086, by decide⟩]
def part7 : List (Fin 77381) := [⟨14087, by decide⟩,⟨14088, by decide⟩,⟨14089, by decide⟩,⟨14090, by decide⟩,⟨14091, by decide⟩,⟨14092, by decide⟩,⟨14093, by decide⟩,⟨14094, by decide⟩,⟨14095, by decide⟩,⟨14096, by decide⟩,⟨14097, by decide⟩,⟨14098, by decide⟩,⟨14099, by decide⟩,⟨14100, by decide⟩,⟨14101, by decide⟩,⟨14102, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 13975 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 13975 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_13975
