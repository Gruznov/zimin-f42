import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_18571`: IDs 18571 … 18698

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 18571 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_18571
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨18571, by decide⟩,⟨18572, by decide⟩,⟨18573, by decide⟩,⟨18574, by decide⟩,⟨18575, by decide⟩,⟨18576, by decide⟩,⟨18577, by decide⟩,⟨18578, by decide⟩,⟨18579, by decide⟩,⟨18580, by decide⟩,⟨18581, by decide⟩,⟨18582, by decide⟩,⟨18583, by decide⟩,⟨18584, by decide⟩,⟨18585, by decide⟩,⟨18586, by decide⟩]
def part1 : List (Fin 77381) := [⟨18587, by decide⟩,⟨18588, by decide⟩,⟨18589, by decide⟩,⟨18590, by decide⟩,⟨18591, by decide⟩,⟨18592, by decide⟩,⟨18593, by decide⟩,⟨18594, by decide⟩,⟨18595, by decide⟩,⟨18596, by decide⟩,⟨18597, by decide⟩,⟨18598, by decide⟩,⟨18599, by decide⟩,⟨18600, by decide⟩,⟨18601, by decide⟩,⟨18602, by decide⟩]
def part2 : List (Fin 77381) := [⟨18603, by decide⟩,⟨18604, by decide⟩,⟨18605, by decide⟩,⟨18606, by decide⟩,⟨18607, by decide⟩,⟨18608, by decide⟩,⟨18609, by decide⟩,⟨18610, by decide⟩,⟨18611, by decide⟩,⟨18612, by decide⟩,⟨18613, by decide⟩,⟨18614, by decide⟩,⟨18615, by decide⟩,⟨18616, by decide⟩,⟨18617, by decide⟩,⟨18618, by decide⟩]
def part3 : List (Fin 77381) := [⟨18619, by decide⟩,⟨18620, by decide⟩,⟨18621, by decide⟩,⟨18622, by decide⟩,⟨18623, by decide⟩,⟨18624, by decide⟩,⟨18625, by decide⟩,⟨18626, by decide⟩,⟨18627, by decide⟩,⟨18628, by decide⟩,⟨18629, by decide⟩,⟨18630, by decide⟩,⟨18631, by decide⟩,⟨18632, by decide⟩,⟨18633, by decide⟩,⟨18634, by decide⟩]
def part4 : List (Fin 77381) := [⟨18635, by decide⟩,⟨18636, by decide⟩,⟨18637, by decide⟩,⟨18638, by decide⟩,⟨18639, by decide⟩,⟨18640, by decide⟩,⟨18641, by decide⟩,⟨18642, by decide⟩,⟨18643, by decide⟩,⟨18644, by decide⟩,⟨18645, by decide⟩,⟨18646, by decide⟩,⟨18647, by decide⟩,⟨18648, by decide⟩,⟨18649, by decide⟩,⟨18650, by decide⟩]
def part5 : List (Fin 77381) := [⟨18651, by decide⟩,⟨18652, by decide⟩,⟨18653, by decide⟩,⟨18654, by decide⟩,⟨18655, by decide⟩,⟨18656, by decide⟩,⟨18657, by decide⟩,⟨18658, by decide⟩,⟨18659, by decide⟩,⟨18660, by decide⟩,⟨18661, by decide⟩,⟨18662, by decide⟩,⟨18663, by decide⟩,⟨18664, by decide⟩,⟨18665, by decide⟩,⟨18666, by decide⟩]
def part6 : List (Fin 77381) := [⟨18667, by decide⟩,⟨18668, by decide⟩,⟨18669, by decide⟩,⟨18670, by decide⟩,⟨18671, by decide⟩,⟨18672, by decide⟩,⟨18673, by decide⟩,⟨18674, by decide⟩,⟨18675, by decide⟩,⟨18676, by decide⟩,⟨18677, by decide⟩,⟨18678, by decide⟩,⟨18679, by decide⟩,⟨18680, by decide⟩,⟨18681, by decide⟩,⟨18682, by decide⟩]
def part7 : List (Fin 77381) := [⟨18683, by decide⟩,⟨18684, by decide⟩,⟨18685, by decide⟩,⟨18686, by decide⟩,⟨18687, by decide⟩,⟨18688, by decide⟩,⟨18689, by decide⟩,⟨18690, by decide⟩,⟨18691, by decide⟩,⟨18692, by decide⟩,⟨18693, by decide⟩,⟨18694, by decide⟩,⟨18695, by decide⟩,⟨18696, by decide⟩,⟨18697, by decide⟩,⟨18698, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 18571 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 18571 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_18571
