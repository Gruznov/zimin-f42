import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_55579`: IDs 55579 … 55706

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 55579 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_55579
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨55579, by decide⟩,⟨55580, by decide⟩,⟨55581, by decide⟩,⟨55582, by decide⟩,⟨55583, by decide⟩,⟨55584, by decide⟩,⟨55585, by decide⟩,⟨55586, by decide⟩,⟨55587, by decide⟩,⟨55588, by decide⟩,⟨55589, by decide⟩,⟨55590, by decide⟩,⟨55591, by decide⟩,⟨55592, by decide⟩,⟨55593, by decide⟩,⟨55594, by decide⟩]
def part1 : List (Fin 77381) := [⟨55595, by decide⟩,⟨55596, by decide⟩,⟨55597, by decide⟩,⟨55598, by decide⟩,⟨55599, by decide⟩,⟨55600, by decide⟩,⟨55601, by decide⟩,⟨55602, by decide⟩,⟨55603, by decide⟩,⟨55604, by decide⟩,⟨55605, by decide⟩,⟨55606, by decide⟩,⟨55607, by decide⟩,⟨55608, by decide⟩,⟨55609, by decide⟩,⟨55610, by decide⟩]
def part2 : List (Fin 77381) := [⟨55611, by decide⟩,⟨55612, by decide⟩,⟨55613, by decide⟩,⟨55614, by decide⟩,⟨55615, by decide⟩,⟨55616, by decide⟩,⟨55617, by decide⟩,⟨55618, by decide⟩,⟨55619, by decide⟩,⟨55620, by decide⟩,⟨55621, by decide⟩,⟨55622, by decide⟩,⟨55623, by decide⟩,⟨55624, by decide⟩,⟨55625, by decide⟩,⟨55626, by decide⟩]
def part3 : List (Fin 77381) := [⟨55627, by decide⟩,⟨55628, by decide⟩,⟨55629, by decide⟩,⟨55630, by decide⟩,⟨55631, by decide⟩,⟨55632, by decide⟩,⟨55633, by decide⟩,⟨55634, by decide⟩,⟨55635, by decide⟩,⟨55636, by decide⟩,⟨55637, by decide⟩,⟨55638, by decide⟩,⟨55639, by decide⟩,⟨55640, by decide⟩,⟨55641, by decide⟩,⟨55642, by decide⟩]
def part4 : List (Fin 77381) := [⟨55643, by decide⟩,⟨55644, by decide⟩,⟨55645, by decide⟩,⟨55646, by decide⟩,⟨55647, by decide⟩,⟨55648, by decide⟩,⟨55649, by decide⟩,⟨55650, by decide⟩,⟨55651, by decide⟩,⟨55652, by decide⟩,⟨55653, by decide⟩,⟨55654, by decide⟩,⟨55655, by decide⟩,⟨55656, by decide⟩,⟨55657, by decide⟩,⟨55658, by decide⟩]
def part5 : List (Fin 77381) := [⟨55659, by decide⟩,⟨55660, by decide⟩,⟨55661, by decide⟩,⟨55662, by decide⟩,⟨55663, by decide⟩,⟨55664, by decide⟩,⟨55665, by decide⟩,⟨55666, by decide⟩,⟨55667, by decide⟩,⟨55668, by decide⟩,⟨55669, by decide⟩,⟨55670, by decide⟩,⟨55671, by decide⟩,⟨55672, by decide⟩,⟨55673, by decide⟩,⟨55674, by decide⟩]
def part6 : List (Fin 77381) := [⟨55675, by decide⟩,⟨55676, by decide⟩,⟨55677, by decide⟩,⟨55678, by decide⟩,⟨55679, by decide⟩,⟨55680, by decide⟩,⟨55681, by decide⟩,⟨55682, by decide⟩,⟨55683, by decide⟩,⟨55684, by decide⟩,⟨55685, by decide⟩,⟨55686, by decide⟩,⟨55687, by decide⟩,⟨55688, by decide⟩,⟨55689, by decide⟩,⟨55690, by decide⟩]
def part7 : List (Fin 77381) := [⟨55691, by decide⟩,⟨55692, by decide⟩,⟨55693, by decide⟩,⟨55694, by decide⟩,⟨55695, by decide⟩,⟨55696, by decide⟩,⟨55697, by decide⟩,⟨55698, by decide⟩,⟨55699, by decide⟩,⟨55700, by decide⟩,⟨55701, by decide⟩,⟨55702, by decide⟩,⟨55703, by decide⟩,⟨55704, by decide⟩,⟨55705, by decide⟩,⟨55706, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 55579 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 55579 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_55579
