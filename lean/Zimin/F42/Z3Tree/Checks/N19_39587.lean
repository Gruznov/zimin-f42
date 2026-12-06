import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_39587`: IDs 39587 … 39714

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 39587 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_39587
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨39587, by decide⟩,⟨39588, by decide⟩,⟨39589, by decide⟩,⟨39590, by decide⟩,⟨39591, by decide⟩,⟨39592, by decide⟩,⟨39593, by decide⟩,⟨39594, by decide⟩,⟨39595, by decide⟩,⟨39596, by decide⟩,⟨39597, by decide⟩,⟨39598, by decide⟩,⟨39599, by decide⟩,⟨39600, by decide⟩,⟨39601, by decide⟩,⟨39602, by decide⟩]
def part1 : List (Fin 77381) := [⟨39603, by decide⟩,⟨39604, by decide⟩,⟨39605, by decide⟩,⟨39606, by decide⟩,⟨39607, by decide⟩,⟨39608, by decide⟩,⟨39609, by decide⟩,⟨39610, by decide⟩,⟨39611, by decide⟩,⟨39612, by decide⟩,⟨39613, by decide⟩,⟨39614, by decide⟩,⟨39615, by decide⟩,⟨39616, by decide⟩,⟨39617, by decide⟩,⟨39618, by decide⟩]
def part2 : List (Fin 77381) := [⟨39619, by decide⟩,⟨39620, by decide⟩,⟨39621, by decide⟩,⟨39622, by decide⟩,⟨39623, by decide⟩,⟨39624, by decide⟩,⟨39625, by decide⟩,⟨39626, by decide⟩,⟨39627, by decide⟩,⟨39628, by decide⟩,⟨39629, by decide⟩,⟨39630, by decide⟩,⟨39631, by decide⟩,⟨39632, by decide⟩,⟨39633, by decide⟩,⟨39634, by decide⟩]
def part3 : List (Fin 77381) := [⟨39635, by decide⟩,⟨39636, by decide⟩,⟨39637, by decide⟩,⟨39638, by decide⟩,⟨39639, by decide⟩,⟨39640, by decide⟩,⟨39641, by decide⟩,⟨39642, by decide⟩,⟨39643, by decide⟩,⟨39644, by decide⟩,⟨39645, by decide⟩,⟨39646, by decide⟩,⟨39647, by decide⟩,⟨39648, by decide⟩,⟨39649, by decide⟩,⟨39650, by decide⟩]
def part4 : List (Fin 77381) := [⟨39651, by decide⟩,⟨39652, by decide⟩,⟨39653, by decide⟩,⟨39654, by decide⟩,⟨39655, by decide⟩,⟨39656, by decide⟩,⟨39657, by decide⟩,⟨39658, by decide⟩,⟨39659, by decide⟩,⟨39660, by decide⟩,⟨39661, by decide⟩,⟨39662, by decide⟩,⟨39663, by decide⟩,⟨39664, by decide⟩,⟨39665, by decide⟩,⟨39666, by decide⟩]
def part5 : List (Fin 77381) := [⟨39667, by decide⟩,⟨39668, by decide⟩,⟨39669, by decide⟩,⟨39670, by decide⟩,⟨39671, by decide⟩,⟨39672, by decide⟩,⟨39673, by decide⟩,⟨39674, by decide⟩,⟨39675, by decide⟩,⟨39676, by decide⟩,⟨39677, by decide⟩,⟨39678, by decide⟩,⟨39679, by decide⟩,⟨39680, by decide⟩,⟨39681, by decide⟩,⟨39682, by decide⟩]
def part6 : List (Fin 77381) := [⟨39683, by decide⟩,⟨39684, by decide⟩,⟨39685, by decide⟩,⟨39686, by decide⟩,⟨39687, by decide⟩,⟨39688, by decide⟩,⟨39689, by decide⟩,⟨39690, by decide⟩,⟨39691, by decide⟩,⟨39692, by decide⟩,⟨39693, by decide⟩,⟨39694, by decide⟩,⟨39695, by decide⟩,⟨39696, by decide⟩,⟨39697, by decide⟩,⟨39698, by decide⟩]
def part7 : List (Fin 77381) := [⟨39699, by decide⟩,⟨39700, by decide⟩,⟨39701, by decide⟩,⟨39702, by decide⟩,⟨39703, by decide⟩,⟨39704, by decide⟩,⟨39705, by decide⟩,⟨39706, by decide⟩,⟨39707, by decide⟩,⟨39708, by decide⟩,⟨39709, by decide⟩,⟨39710, by decide⟩,⟨39711, by decide⟩,⟨39712, by decide⟩,⟨39713, by decide⟩,⟨39714, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 39587 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 39587 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_39587
