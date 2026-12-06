import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_66627`: IDs 66627 … 66754

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 66627 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_66627
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨66627, by decide⟩,⟨66628, by decide⟩,⟨66629, by decide⟩,⟨66630, by decide⟩,⟨66631, by decide⟩,⟨66632, by decide⟩,⟨66633, by decide⟩,⟨66634, by decide⟩,⟨66635, by decide⟩,⟨66636, by decide⟩,⟨66637, by decide⟩,⟨66638, by decide⟩,⟨66639, by decide⟩,⟨66640, by decide⟩,⟨66641, by decide⟩,⟨66642, by decide⟩]
def part1 : List (Fin 77381) := [⟨66643, by decide⟩,⟨66644, by decide⟩,⟨66645, by decide⟩,⟨66646, by decide⟩,⟨66647, by decide⟩,⟨66648, by decide⟩,⟨66649, by decide⟩,⟨66650, by decide⟩,⟨66651, by decide⟩,⟨66652, by decide⟩,⟨66653, by decide⟩,⟨66654, by decide⟩,⟨66655, by decide⟩,⟨66656, by decide⟩,⟨66657, by decide⟩,⟨66658, by decide⟩]
def part2 : List (Fin 77381) := [⟨66659, by decide⟩,⟨66660, by decide⟩,⟨66661, by decide⟩,⟨66662, by decide⟩,⟨66663, by decide⟩,⟨66664, by decide⟩,⟨66665, by decide⟩,⟨66666, by decide⟩,⟨66667, by decide⟩,⟨66668, by decide⟩,⟨66669, by decide⟩,⟨66670, by decide⟩,⟨66671, by decide⟩,⟨66672, by decide⟩,⟨66673, by decide⟩,⟨66674, by decide⟩]
def part3 : List (Fin 77381) := [⟨66675, by decide⟩,⟨66676, by decide⟩,⟨66677, by decide⟩,⟨66678, by decide⟩,⟨66679, by decide⟩,⟨66680, by decide⟩,⟨66681, by decide⟩,⟨66682, by decide⟩,⟨66683, by decide⟩,⟨66684, by decide⟩,⟨66685, by decide⟩,⟨66686, by decide⟩,⟨66687, by decide⟩,⟨66688, by decide⟩,⟨66689, by decide⟩,⟨66690, by decide⟩]
def part4 : List (Fin 77381) := [⟨66691, by decide⟩,⟨66692, by decide⟩,⟨66693, by decide⟩,⟨66694, by decide⟩,⟨66695, by decide⟩,⟨66696, by decide⟩,⟨66697, by decide⟩,⟨66698, by decide⟩,⟨66699, by decide⟩,⟨66700, by decide⟩,⟨66701, by decide⟩,⟨66702, by decide⟩,⟨66703, by decide⟩,⟨66704, by decide⟩,⟨66705, by decide⟩,⟨66706, by decide⟩]
def part5 : List (Fin 77381) := [⟨66707, by decide⟩,⟨66708, by decide⟩,⟨66709, by decide⟩,⟨66710, by decide⟩,⟨66711, by decide⟩,⟨66712, by decide⟩,⟨66713, by decide⟩,⟨66714, by decide⟩,⟨66715, by decide⟩,⟨66716, by decide⟩,⟨66717, by decide⟩,⟨66718, by decide⟩,⟨66719, by decide⟩,⟨66720, by decide⟩,⟨66721, by decide⟩,⟨66722, by decide⟩]
def part6 : List (Fin 77381) := [⟨66723, by decide⟩,⟨66724, by decide⟩,⟨66725, by decide⟩,⟨66726, by decide⟩,⟨66727, by decide⟩,⟨66728, by decide⟩,⟨66729, by decide⟩,⟨66730, by decide⟩,⟨66731, by decide⟩,⟨66732, by decide⟩,⟨66733, by decide⟩,⟨66734, by decide⟩,⟨66735, by decide⟩,⟨66736, by decide⟩,⟨66737, by decide⟩,⟨66738, by decide⟩]
def part7 : List (Fin 77381) := [⟨66739, by decide⟩,⟨66740, by decide⟩,⟨66741, by decide⟩,⟨66742, by decide⟩,⟨66743, by decide⟩,⟨66744, by decide⟩,⟨66745, by decide⟩,⟨66746, by decide⟩,⟨66747, by decide⟩,⟨66748, by decide⟩,⟨66749, by decide⟩,⟨66750, by decide⟩,⟨66751, by decide⟩,⟨66752, by decide⟩,⟨66753, by decide⟩,⟨66754, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 66627 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 66627 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_66627
