import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_64579`: IDs 64579 … 64706

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 64579 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_64579
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨64579, by decide⟩,⟨64580, by decide⟩,⟨64581, by decide⟩,⟨64582, by decide⟩,⟨64583, by decide⟩,⟨64584, by decide⟩,⟨64585, by decide⟩,⟨64586, by decide⟩,⟨64587, by decide⟩,⟨64588, by decide⟩,⟨64589, by decide⟩,⟨64590, by decide⟩,⟨64591, by decide⟩,⟨64592, by decide⟩,⟨64593, by decide⟩,⟨64594, by decide⟩]
def part1 : List (Fin 77381) := [⟨64595, by decide⟩,⟨64596, by decide⟩,⟨64597, by decide⟩,⟨64598, by decide⟩,⟨64599, by decide⟩,⟨64600, by decide⟩,⟨64601, by decide⟩,⟨64602, by decide⟩,⟨64603, by decide⟩,⟨64604, by decide⟩,⟨64605, by decide⟩,⟨64606, by decide⟩,⟨64607, by decide⟩,⟨64608, by decide⟩,⟨64609, by decide⟩,⟨64610, by decide⟩]
def part2 : List (Fin 77381) := [⟨64611, by decide⟩,⟨64612, by decide⟩,⟨64613, by decide⟩,⟨64614, by decide⟩,⟨64615, by decide⟩,⟨64616, by decide⟩,⟨64617, by decide⟩,⟨64618, by decide⟩,⟨64619, by decide⟩,⟨64620, by decide⟩,⟨64621, by decide⟩,⟨64622, by decide⟩,⟨64623, by decide⟩,⟨64624, by decide⟩,⟨64625, by decide⟩,⟨64626, by decide⟩]
def part3 : List (Fin 77381) := [⟨64627, by decide⟩,⟨64628, by decide⟩,⟨64629, by decide⟩,⟨64630, by decide⟩,⟨64631, by decide⟩,⟨64632, by decide⟩,⟨64633, by decide⟩,⟨64634, by decide⟩,⟨64635, by decide⟩,⟨64636, by decide⟩,⟨64637, by decide⟩,⟨64638, by decide⟩,⟨64639, by decide⟩,⟨64640, by decide⟩,⟨64641, by decide⟩,⟨64642, by decide⟩]
def part4 : List (Fin 77381) := [⟨64643, by decide⟩,⟨64644, by decide⟩,⟨64645, by decide⟩,⟨64646, by decide⟩,⟨64647, by decide⟩,⟨64648, by decide⟩,⟨64649, by decide⟩,⟨64650, by decide⟩,⟨64651, by decide⟩,⟨64652, by decide⟩,⟨64653, by decide⟩,⟨64654, by decide⟩,⟨64655, by decide⟩,⟨64656, by decide⟩,⟨64657, by decide⟩,⟨64658, by decide⟩]
def part5 : List (Fin 77381) := [⟨64659, by decide⟩,⟨64660, by decide⟩,⟨64661, by decide⟩,⟨64662, by decide⟩,⟨64663, by decide⟩,⟨64664, by decide⟩,⟨64665, by decide⟩,⟨64666, by decide⟩,⟨64667, by decide⟩,⟨64668, by decide⟩,⟨64669, by decide⟩,⟨64670, by decide⟩,⟨64671, by decide⟩,⟨64672, by decide⟩,⟨64673, by decide⟩,⟨64674, by decide⟩]
def part6 : List (Fin 77381) := [⟨64675, by decide⟩,⟨64676, by decide⟩,⟨64677, by decide⟩,⟨64678, by decide⟩,⟨64679, by decide⟩,⟨64680, by decide⟩,⟨64681, by decide⟩,⟨64682, by decide⟩,⟨64683, by decide⟩,⟨64684, by decide⟩,⟨64685, by decide⟩,⟨64686, by decide⟩,⟨64687, by decide⟩,⟨64688, by decide⟩,⟨64689, by decide⟩,⟨64690, by decide⟩]
def part7 : List (Fin 77381) := [⟨64691, by decide⟩,⟨64692, by decide⟩,⟨64693, by decide⟩,⟨64694, by decide⟩,⟨64695, by decide⟩,⟨64696, by decide⟩,⟨64697, by decide⟩,⟨64698, by decide⟩,⟨64699, by decide⟩,⟨64700, by decide⟩,⟨64701, by decide⟩,⟨64702, by decide⟩,⟨64703, by decide⟩,⟨64704, by decide⟩,⟨64705, by decide⟩,⟨64706, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 64579 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 64579 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_64579
