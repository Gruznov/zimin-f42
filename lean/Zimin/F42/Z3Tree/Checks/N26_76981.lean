import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N26_76981`: IDs 76981 … 77108

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 76981 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N26_76981
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨76981, by decide⟩,⟨76982, by decide⟩,⟨76983, by decide⟩,⟨76984, by decide⟩,⟨76985, by decide⟩,⟨76986, by decide⟩,⟨76987, by decide⟩,⟨76988, by decide⟩,⟨76989, by decide⟩,⟨76990, by decide⟩,⟨76991, by decide⟩,⟨76992, by decide⟩,⟨76993, by decide⟩,⟨76994, by decide⟩,⟨76995, by decide⟩,⟨76996, by decide⟩]
def part1 : List (Fin 77381) := [⟨76997, by decide⟩,⟨76998, by decide⟩,⟨76999, by decide⟩,⟨77000, by decide⟩,⟨77001, by decide⟩,⟨77002, by decide⟩,⟨77003, by decide⟩,⟨77004, by decide⟩,⟨77005, by decide⟩,⟨77006, by decide⟩,⟨77007, by decide⟩,⟨77008, by decide⟩,⟨77009, by decide⟩,⟨77010, by decide⟩,⟨77011, by decide⟩,⟨77012, by decide⟩]
def part2 : List (Fin 77381) := [⟨77013, by decide⟩,⟨77014, by decide⟩,⟨77015, by decide⟩,⟨77016, by decide⟩,⟨77017, by decide⟩,⟨77018, by decide⟩,⟨77019, by decide⟩,⟨77020, by decide⟩,⟨77021, by decide⟩,⟨77022, by decide⟩,⟨77023, by decide⟩,⟨77024, by decide⟩,⟨77025, by decide⟩,⟨77026, by decide⟩,⟨77027, by decide⟩,⟨77028, by decide⟩]
def part3 : List (Fin 77381) := [⟨77029, by decide⟩,⟨77030, by decide⟩,⟨77031, by decide⟩,⟨77032, by decide⟩,⟨77033, by decide⟩,⟨77034, by decide⟩,⟨77035, by decide⟩,⟨77036, by decide⟩,⟨77037, by decide⟩,⟨77038, by decide⟩,⟨77039, by decide⟩,⟨77040, by decide⟩,⟨77041, by decide⟩,⟨77042, by decide⟩,⟨77043, by decide⟩,⟨77044, by decide⟩]
def part4 : List (Fin 77381) := [⟨77045, by decide⟩,⟨77046, by decide⟩,⟨77047, by decide⟩,⟨77048, by decide⟩,⟨77049, by decide⟩,⟨77050, by decide⟩,⟨77051, by decide⟩,⟨77052, by decide⟩,⟨77053, by decide⟩,⟨77054, by decide⟩,⟨77055, by decide⟩,⟨77056, by decide⟩,⟨77057, by decide⟩,⟨77058, by decide⟩,⟨77059, by decide⟩,⟨77060, by decide⟩]
def part5 : List (Fin 77381) := [⟨77061, by decide⟩,⟨77062, by decide⟩,⟨77063, by decide⟩,⟨77064, by decide⟩,⟨77065, by decide⟩,⟨77066, by decide⟩,⟨77067, by decide⟩,⟨77068, by decide⟩,⟨77069, by decide⟩,⟨77070, by decide⟩,⟨77071, by decide⟩,⟨77072, by decide⟩,⟨77073, by decide⟩,⟨77074, by decide⟩,⟨77075, by decide⟩,⟨77076, by decide⟩]
def part6 : List (Fin 77381) := [⟨77077, by decide⟩,⟨77078, by decide⟩,⟨77079, by decide⟩,⟨77080, by decide⟩,⟨77081, by decide⟩,⟨77082, by decide⟩,⟨77083, by decide⟩,⟨77084, by decide⟩,⟨77085, by decide⟩,⟨77086, by decide⟩,⟨77087, by decide⟩,⟨77088, by decide⟩,⟨77089, by decide⟩,⟨77090, by decide⟩,⟨77091, by decide⟩,⟨77092, by decide⟩]
def part7 : List (Fin 77381) := [⟨77093, by decide⟩,⟨77094, by decide⟩,⟨77095, by decide⟩,⟨77096, by decide⟩,⟨77097, by decide⟩,⟨77098, by decide⟩,⟨77099, by decide⟩,⟨77100, by decide⟩,⟨77101, by decide⟩,⟨77102, by decide⟩,⟨77103, by decide⟩,⟨77104, by decide⟩,⟨77105, by decide⟩,⟨77106, by decide⟩,⟨77107, by decide⟩,⟨77108, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 76981 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 76981 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N26_76981
