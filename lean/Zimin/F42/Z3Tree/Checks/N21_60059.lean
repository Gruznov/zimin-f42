import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_60059`: IDs 60059 … 60186

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 60059 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_60059
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨60059, by decide⟩,⟨60060, by decide⟩,⟨60061, by decide⟩,⟨60062, by decide⟩,⟨60063, by decide⟩,⟨60064, by decide⟩,⟨60065, by decide⟩,⟨60066, by decide⟩,⟨60067, by decide⟩,⟨60068, by decide⟩,⟨60069, by decide⟩,⟨60070, by decide⟩,⟨60071, by decide⟩,⟨60072, by decide⟩,⟨60073, by decide⟩,⟨60074, by decide⟩]
def part1 : List (Fin 77381) := [⟨60075, by decide⟩,⟨60076, by decide⟩,⟨60077, by decide⟩,⟨60078, by decide⟩,⟨60079, by decide⟩,⟨60080, by decide⟩,⟨60081, by decide⟩,⟨60082, by decide⟩,⟨60083, by decide⟩,⟨60084, by decide⟩,⟨60085, by decide⟩,⟨60086, by decide⟩,⟨60087, by decide⟩,⟨60088, by decide⟩,⟨60089, by decide⟩,⟨60090, by decide⟩]
def part2 : List (Fin 77381) := [⟨60091, by decide⟩,⟨60092, by decide⟩,⟨60093, by decide⟩,⟨60094, by decide⟩,⟨60095, by decide⟩,⟨60096, by decide⟩,⟨60097, by decide⟩,⟨60098, by decide⟩,⟨60099, by decide⟩,⟨60100, by decide⟩,⟨60101, by decide⟩,⟨60102, by decide⟩,⟨60103, by decide⟩,⟨60104, by decide⟩,⟨60105, by decide⟩,⟨60106, by decide⟩]
def part3 : List (Fin 77381) := [⟨60107, by decide⟩,⟨60108, by decide⟩,⟨60109, by decide⟩,⟨60110, by decide⟩,⟨60111, by decide⟩,⟨60112, by decide⟩,⟨60113, by decide⟩,⟨60114, by decide⟩,⟨60115, by decide⟩,⟨60116, by decide⟩,⟨60117, by decide⟩,⟨60118, by decide⟩,⟨60119, by decide⟩,⟨60120, by decide⟩,⟨60121, by decide⟩,⟨60122, by decide⟩]
def part4 : List (Fin 77381) := [⟨60123, by decide⟩,⟨60124, by decide⟩,⟨60125, by decide⟩,⟨60126, by decide⟩,⟨60127, by decide⟩,⟨60128, by decide⟩,⟨60129, by decide⟩,⟨60130, by decide⟩,⟨60131, by decide⟩,⟨60132, by decide⟩,⟨60133, by decide⟩,⟨60134, by decide⟩,⟨60135, by decide⟩,⟨60136, by decide⟩,⟨60137, by decide⟩,⟨60138, by decide⟩]
def part5 : List (Fin 77381) := [⟨60139, by decide⟩,⟨60140, by decide⟩,⟨60141, by decide⟩,⟨60142, by decide⟩,⟨60143, by decide⟩,⟨60144, by decide⟩,⟨60145, by decide⟩,⟨60146, by decide⟩,⟨60147, by decide⟩,⟨60148, by decide⟩,⟨60149, by decide⟩,⟨60150, by decide⟩,⟨60151, by decide⟩,⟨60152, by decide⟩,⟨60153, by decide⟩,⟨60154, by decide⟩]
def part6 : List (Fin 77381) := [⟨60155, by decide⟩,⟨60156, by decide⟩,⟨60157, by decide⟩,⟨60158, by decide⟩,⟨60159, by decide⟩,⟨60160, by decide⟩,⟨60161, by decide⟩,⟨60162, by decide⟩,⟨60163, by decide⟩,⟨60164, by decide⟩,⟨60165, by decide⟩,⟨60166, by decide⟩,⟨60167, by decide⟩,⟨60168, by decide⟩,⟨60169, by decide⟩,⟨60170, by decide⟩]
def part7 : List (Fin 77381) := [⟨60171, by decide⟩,⟨60172, by decide⟩,⟨60173, by decide⟩,⟨60174, by decide⟩,⟨60175, by decide⟩,⟨60176, by decide⟩,⟨60177, by decide⟩,⟨60178, by decide⟩,⟨60179, by decide⟩,⟨60180, by decide⟩,⟨60181, by decide⟩,⟨60182, by decide⟩,⟨60183, by decide⟩,⟨60184, by decide⟩,⟨60185, by decide⟩,⟨60186, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 60059 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 60059 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_60059
