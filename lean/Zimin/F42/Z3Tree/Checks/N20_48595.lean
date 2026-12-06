import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_48595`: IDs 48595 … 48722

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 48595 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_48595
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨48595, by decide⟩,⟨48596, by decide⟩,⟨48597, by decide⟩,⟨48598, by decide⟩,⟨48599, by decide⟩,⟨48600, by decide⟩,⟨48601, by decide⟩,⟨48602, by decide⟩,⟨48603, by decide⟩,⟨48604, by decide⟩,⟨48605, by decide⟩,⟨48606, by decide⟩,⟨48607, by decide⟩,⟨48608, by decide⟩,⟨48609, by decide⟩,⟨48610, by decide⟩]
def part1 : List (Fin 77381) := [⟨48611, by decide⟩,⟨48612, by decide⟩,⟨48613, by decide⟩,⟨48614, by decide⟩,⟨48615, by decide⟩,⟨48616, by decide⟩,⟨48617, by decide⟩,⟨48618, by decide⟩,⟨48619, by decide⟩,⟨48620, by decide⟩,⟨48621, by decide⟩,⟨48622, by decide⟩,⟨48623, by decide⟩,⟨48624, by decide⟩,⟨48625, by decide⟩,⟨48626, by decide⟩]
def part2 : List (Fin 77381) := [⟨48627, by decide⟩,⟨48628, by decide⟩,⟨48629, by decide⟩,⟨48630, by decide⟩,⟨48631, by decide⟩,⟨48632, by decide⟩,⟨48633, by decide⟩,⟨48634, by decide⟩,⟨48635, by decide⟩,⟨48636, by decide⟩,⟨48637, by decide⟩,⟨48638, by decide⟩,⟨48639, by decide⟩,⟨48640, by decide⟩,⟨48641, by decide⟩,⟨48642, by decide⟩]
def part3 : List (Fin 77381) := [⟨48643, by decide⟩,⟨48644, by decide⟩,⟨48645, by decide⟩,⟨48646, by decide⟩,⟨48647, by decide⟩,⟨48648, by decide⟩,⟨48649, by decide⟩,⟨48650, by decide⟩,⟨48651, by decide⟩,⟨48652, by decide⟩,⟨48653, by decide⟩,⟨48654, by decide⟩,⟨48655, by decide⟩,⟨48656, by decide⟩,⟨48657, by decide⟩,⟨48658, by decide⟩]
def part4 : List (Fin 77381) := [⟨48659, by decide⟩,⟨48660, by decide⟩,⟨48661, by decide⟩,⟨48662, by decide⟩,⟨48663, by decide⟩,⟨48664, by decide⟩,⟨48665, by decide⟩,⟨48666, by decide⟩,⟨48667, by decide⟩,⟨48668, by decide⟩,⟨48669, by decide⟩,⟨48670, by decide⟩,⟨48671, by decide⟩,⟨48672, by decide⟩,⟨48673, by decide⟩,⟨48674, by decide⟩]
def part5 : List (Fin 77381) := [⟨48675, by decide⟩,⟨48676, by decide⟩,⟨48677, by decide⟩,⟨48678, by decide⟩,⟨48679, by decide⟩,⟨48680, by decide⟩,⟨48681, by decide⟩,⟨48682, by decide⟩,⟨48683, by decide⟩,⟨48684, by decide⟩,⟨48685, by decide⟩,⟨48686, by decide⟩,⟨48687, by decide⟩,⟨48688, by decide⟩,⟨48689, by decide⟩,⟨48690, by decide⟩]
def part6 : List (Fin 77381) := [⟨48691, by decide⟩,⟨48692, by decide⟩,⟨48693, by decide⟩,⟨48694, by decide⟩,⟨48695, by decide⟩,⟨48696, by decide⟩,⟨48697, by decide⟩,⟨48698, by decide⟩,⟨48699, by decide⟩,⟨48700, by decide⟩,⟨48701, by decide⟩,⟨48702, by decide⟩,⟨48703, by decide⟩,⟨48704, by decide⟩,⟨48705, by decide⟩,⟨48706, by decide⟩]
def part7 : List (Fin 77381) := [⟨48707, by decide⟩,⟨48708, by decide⟩,⟨48709, by decide⟩,⟨48710, by decide⟩,⟨48711, by decide⟩,⟨48712, by decide⟩,⟨48713, by decide⟩,⟨48714, by decide⟩,⟨48715, by decide⟩,⟨48716, by decide⟩,⟨48717, by decide⟩,⟨48718, by decide⟩,⟨48719, by decide⟩,⟨48720, by decide⟩,⟨48721, by decide⟩,⟨48722, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 48595 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 48595 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_48595
