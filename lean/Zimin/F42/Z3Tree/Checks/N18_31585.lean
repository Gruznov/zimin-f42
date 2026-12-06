import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_31585`: IDs 31585 … 31712

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 31585 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_31585
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨31585, by decide⟩,⟨31586, by decide⟩,⟨31587, by decide⟩,⟨31588, by decide⟩,⟨31589, by decide⟩,⟨31590, by decide⟩,⟨31591, by decide⟩,⟨31592, by decide⟩,⟨31593, by decide⟩,⟨31594, by decide⟩,⟨31595, by decide⟩,⟨31596, by decide⟩,⟨31597, by decide⟩,⟨31598, by decide⟩,⟨31599, by decide⟩,⟨31600, by decide⟩]
def part1 : List (Fin 77381) := [⟨31601, by decide⟩,⟨31602, by decide⟩,⟨31603, by decide⟩,⟨31604, by decide⟩,⟨31605, by decide⟩,⟨31606, by decide⟩,⟨31607, by decide⟩,⟨31608, by decide⟩,⟨31609, by decide⟩,⟨31610, by decide⟩,⟨31611, by decide⟩,⟨31612, by decide⟩,⟨31613, by decide⟩,⟨31614, by decide⟩,⟨31615, by decide⟩,⟨31616, by decide⟩]
def part2 : List (Fin 77381) := [⟨31617, by decide⟩,⟨31618, by decide⟩,⟨31619, by decide⟩,⟨31620, by decide⟩,⟨31621, by decide⟩,⟨31622, by decide⟩,⟨31623, by decide⟩,⟨31624, by decide⟩,⟨31625, by decide⟩,⟨31626, by decide⟩,⟨31627, by decide⟩,⟨31628, by decide⟩,⟨31629, by decide⟩,⟨31630, by decide⟩,⟨31631, by decide⟩,⟨31632, by decide⟩]
def part3 : List (Fin 77381) := [⟨31633, by decide⟩,⟨31634, by decide⟩,⟨31635, by decide⟩,⟨31636, by decide⟩,⟨31637, by decide⟩,⟨31638, by decide⟩,⟨31639, by decide⟩,⟨31640, by decide⟩,⟨31641, by decide⟩,⟨31642, by decide⟩,⟨31643, by decide⟩,⟨31644, by decide⟩,⟨31645, by decide⟩,⟨31646, by decide⟩,⟨31647, by decide⟩,⟨31648, by decide⟩]
def part4 : List (Fin 77381) := [⟨31649, by decide⟩,⟨31650, by decide⟩,⟨31651, by decide⟩,⟨31652, by decide⟩,⟨31653, by decide⟩,⟨31654, by decide⟩,⟨31655, by decide⟩,⟨31656, by decide⟩,⟨31657, by decide⟩,⟨31658, by decide⟩,⟨31659, by decide⟩,⟨31660, by decide⟩,⟨31661, by decide⟩,⟨31662, by decide⟩,⟨31663, by decide⟩,⟨31664, by decide⟩]
def part5 : List (Fin 77381) := [⟨31665, by decide⟩,⟨31666, by decide⟩,⟨31667, by decide⟩,⟨31668, by decide⟩,⟨31669, by decide⟩,⟨31670, by decide⟩,⟨31671, by decide⟩,⟨31672, by decide⟩,⟨31673, by decide⟩,⟨31674, by decide⟩,⟨31675, by decide⟩,⟨31676, by decide⟩,⟨31677, by decide⟩,⟨31678, by decide⟩,⟨31679, by decide⟩,⟨31680, by decide⟩]
def part6 : List (Fin 77381) := [⟨31681, by decide⟩,⟨31682, by decide⟩,⟨31683, by decide⟩,⟨31684, by decide⟩,⟨31685, by decide⟩,⟨31686, by decide⟩,⟨31687, by decide⟩,⟨31688, by decide⟩,⟨31689, by decide⟩,⟨31690, by decide⟩,⟨31691, by decide⟩,⟨31692, by decide⟩,⟨31693, by decide⟩,⟨31694, by decide⟩,⟨31695, by decide⟩,⟨31696, by decide⟩]
def part7 : List (Fin 77381) := [⟨31697, by decide⟩,⟨31698, by decide⟩,⟨31699, by decide⟩,⟨31700, by decide⟩,⟨31701, by decide⟩,⟨31702, by decide⟩,⟨31703, by decide⟩,⟨31704, by decide⟩,⟨31705, by decide⟩,⟨31706, by decide⟩,⟨31707, by decide⟩,⟨31708, by decide⟩,⟨31709, by decide⟩,⟨31710, by decide⟩,⟨31711, by decide⟩,⟨31712, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 31585 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 31585 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_31585
