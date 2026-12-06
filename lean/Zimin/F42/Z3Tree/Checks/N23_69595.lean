import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_69595`: IDs 69595 … 69722

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 69595 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_69595
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨69595, by decide⟩,⟨69596, by decide⟩,⟨69597, by decide⟩,⟨69598, by decide⟩,⟨69599, by decide⟩,⟨69600, by decide⟩,⟨69601, by decide⟩,⟨69602, by decide⟩,⟨69603, by decide⟩,⟨69604, by decide⟩,⟨69605, by decide⟩,⟨69606, by decide⟩,⟨69607, by decide⟩,⟨69608, by decide⟩,⟨69609, by decide⟩,⟨69610, by decide⟩]
def part1 : List (Fin 77381) := [⟨69611, by decide⟩,⟨69612, by decide⟩,⟨69613, by decide⟩,⟨69614, by decide⟩,⟨69615, by decide⟩,⟨69616, by decide⟩,⟨69617, by decide⟩,⟨69618, by decide⟩,⟨69619, by decide⟩,⟨69620, by decide⟩,⟨69621, by decide⟩,⟨69622, by decide⟩,⟨69623, by decide⟩,⟨69624, by decide⟩,⟨69625, by decide⟩,⟨69626, by decide⟩]
def part2 : List (Fin 77381) := [⟨69627, by decide⟩,⟨69628, by decide⟩,⟨69629, by decide⟩,⟨69630, by decide⟩,⟨69631, by decide⟩,⟨69632, by decide⟩,⟨69633, by decide⟩,⟨69634, by decide⟩,⟨69635, by decide⟩,⟨69636, by decide⟩,⟨69637, by decide⟩,⟨69638, by decide⟩,⟨69639, by decide⟩,⟨69640, by decide⟩,⟨69641, by decide⟩,⟨69642, by decide⟩]
def part3 : List (Fin 77381) := [⟨69643, by decide⟩,⟨69644, by decide⟩,⟨69645, by decide⟩,⟨69646, by decide⟩,⟨69647, by decide⟩,⟨69648, by decide⟩,⟨69649, by decide⟩,⟨69650, by decide⟩,⟨69651, by decide⟩,⟨69652, by decide⟩,⟨69653, by decide⟩,⟨69654, by decide⟩,⟨69655, by decide⟩,⟨69656, by decide⟩,⟨69657, by decide⟩,⟨69658, by decide⟩]
def part4 : List (Fin 77381) := [⟨69659, by decide⟩,⟨69660, by decide⟩,⟨69661, by decide⟩,⟨69662, by decide⟩,⟨69663, by decide⟩,⟨69664, by decide⟩,⟨69665, by decide⟩,⟨69666, by decide⟩,⟨69667, by decide⟩,⟨69668, by decide⟩,⟨69669, by decide⟩,⟨69670, by decide⟩,⟨69671, by decide⟩,⟨69672, by decide⟩,⟨69673, by decide⟩,⟨69674, by decide⟩]
def part5 : List (Fin 77381) := [⟨69675, by decide⟩,⟨69676, by decide⟩,⟨69677, by decide⟩,⟨69678, by decide⟩,⟨69679, by decide⟩,⟨69680, by decide⟩,⟨69681, by decide⟩,⟨69682, by decide⟩,⟨69683, by decide⟩,⟨69684, by decide⟩,⟨69685, by decide⟩,⟨69686, by decide⟩,⟨69687, by decide⟩,⟨69688, by decide⟩,⟨69689, by decide⟩,⟨69690, by decide⟩]
def part6 : List (Fin 77381) := [⟨69691, by decide⟩,⟨69692, by decide⟩,⟨69693, by decide⟩,⟨69694, by decide⟩,⟨69695, by decide⟩,⟨69696, by decide⟩,⟨69697, by decide⟩,⟨69698, by decide⟩,⟨69699, by decide⟩,⟨69700, by decide⟩,⟨69701, by decide⟩,⟨69702, by decide⟩,⟨69703, by decide⟩,⟨69704, by decide⟩,⟨69705, by decide⟩,⟨69706, by decide⟩]
def part7 : List (Fin 77381) := [⟨69707, by decide⟩,⟨69708, by decide⟩,⟨69709, by decide⟩,⟨69710, by decide⟩,⟨69711, by decide⟩,⟨69712, by decide⟩,⟨69713, by decide⟩,⟨69714, by decide⟩,⟨69715, by decide⟩,⟨69716, by decide⟩,⟨69717, by decide⟩,⟨69718, by decide⟩,⟨69719, by decide⟩,⟨69720, by decide⟩,⟨69721, by decide⟩,⟨69722, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 69595 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 69595 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_69595
