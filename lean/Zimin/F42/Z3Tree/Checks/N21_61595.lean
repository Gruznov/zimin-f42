import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_61595`: IDs 61595 … 61722

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 61595 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_61595
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨61595, by decide⟩,⟨61596, by decide⟩,⟨61597, by decide⟩,⟨61598, by decide⟩,⟨61599, by decide⟩,⟨61600, by decide⟩,⟨61601, by decide⟩,⟨61602, by decide⟩,⟨61603, by decide⟩,⟨61604, by decide⟩,⟨61605, by decide⟩,⟨61606, by decide⟩,⟨61607, by decide⟩,⟨61608, by decide⟩,⟨61609, by decide⟩,⟨61610, by decide⟩]
def part1 : List (Fin 77381) := [⟨61611, by decide⟩,⟨61612, by decide⟩,⟨61613, by decide⟩,⟨61614, by decide⟩,⟨61615, by decide⟩,⟨61616, by decide⟩,⟨61617, by decide⟩,⟨61618, by decide⟩,⟨61619, by decide⟩,⟨61620, by decide⟩,⟨61621, by decide⟩,⟨61622, by decide⟩,⟨61623, by decide⟩,⟨61624, by decide⟩,⟨61625, by decide⟩,⟨61626, by decide⟩]
def part2 : List (Fin 77381) := [⟨61627, by decide⟩,⟨61628, by decide⟩,⟨61629, by decide⟩,⟨61630, by decide⟩,⟨61631, by decide⟩,⟨61632, by decide⟩,⟨61633, by decide⟩,⟨61634, by decide⟩,⟨61635, by decide⟩,⟨61636, by decide⟩,⟨61637, by decide⟩,⟨61638, by decide⟩,⟨61639, by decide⟩,⟨61640, by decide⟩,⟨61641, by decide⟩,⟨61642, by decide⟩]
def part3 : List (Fin 77381) := [⟨61643, by decide⟩,⟨61644, by decide⟩,⟨61645, by decide⟩,⟨61646, by decide⟩,⟨61647, by decide⟩,⟨61648, by decide⟩,⟨61649, by decide⟩,⟨61650, by decide⟩,⟨61651, by decide⟩,⟨61652, by decide⟩,⟨61653, by decide⟩,⟨61654, by decide⟩,⟨61655, by decide⟩,⟨61656, by decide⟩,⟨61657, by decide⟩,⟨61658, by decide⟩]
def part4 : List (Fin 77381) := [⟨61659, by decide⟩,⟨61660, by decide⟩,⟨61661, by decide⟩,⟨61662, by decide⟩,⟨61663, by decide⟩,⟨61664, by decide⟩,⟨61665, by decide⟩,⟨61666, by decide⟩,⟨61667, by decide⟩,⟨61668, by decide⟩,⟨61669, by decide⟩,⟨61670, by decide⟩,⟨61671, by decide⟩,⟨61672, by decide⟩,⟨61673, by decide⟩,⟨61674, by decide⟩]
def part5 : List (Fin 77381) := [⟨61675, by decide⟩,⟨61676, by decide⟩,⟨61677, by decide⟩,⟨61678, by decide⟩,⟨61679, by decide⟩,⟨61680, by decide⟩,⟨61681, by decide⟩,⟨61682, by decide⟩,⟨61683, by decide⟩,⟨61684, by decide⟩,⟨61685, by decide⟩,⟨61686, by decide⟩,⟨61687, by decide⟩,⟨61688, by decide⟩,⟨61689, by decide⟩,⟨61690, by decide⟩]
def part6 : List (Fin 77381) := [⟨61691, by decide⟩,⟨61692, by decide⟩,⟨61693, by decide⟩,⟨61694, by decide⟩,⟨61695, by decide⟩,⟨61696, by decide⟩,⟨61697, by decide⟩,⟨61698, by decide⟩,⟨61699, by decide⟩,⟨61700, by decide⟩,⟨61701, by decide⟩,⟨61702, by decide⟩,⟨61703, by decide⟩,⟨61704, by decide⟩,⟨61705, by decide⟩,⟨61706, by decide⟩]
def part7 : List (Fin 77381) := [⟨61707, by decide⟩,⟨61708, by decide⟩,⟨61709, by decide⟩,⟨61710, by decide⟩,⟨61711, by decide⟩,⟨61712, by decide⟩,⟨61713, by decide⟩,⟨61714, by decide⟩,⟨61715, by decide⟩,⟨61716, by decide⟩,⟨61717, by decide⟩,⟨61718, by decide⟩,⟨61719, by decide⟩,⟨61720, by decide⟩,⟨61721, by decide⟩,⟨61722, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 61595 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 61595 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_61595
