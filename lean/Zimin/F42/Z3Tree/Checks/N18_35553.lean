import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_35553`: IDs 35553 … 35680

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 35553 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_35553
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨35553, by decide⟩,⟨35554, by decide⟩,⟨35555, by decide⟩,⟨35556, by decide⟩,⟨35557, by decide⟩,⟨35558, by decide⟩,⟨35559, by decide⟩,⟨35560, by decide⟩,⟨35561, by decide⟩,⟨35562, by decide⟩,⟨35563, by decide⟩,⟨35564, by decide⟩,⟨35565, by decide⟩,⟨35566, by decide⟩,⟨35567, by decide⟩,⟨35568, by decide⟩]
def part1 : List (Fin 77381) := [⟨35569, by decide⟩,⟨35570, by decide⟩,⟨35571, by decide⟩,⟨35572, by decide⟩,⟨35573, by decide⟩,⟨35574, by decide⟩,⟨35575, by decide⟩,⟨35576, by decide⟩,⟨35577, by decide⟩,⟨35578, by decide⟩,⟨35579, by decide⟩,⟨35580, by decide⟩,⟨35581, by decide⟩,⟨35582, by decide⟩,⟨35583, by decide⟩,⟨35584, by decide⟩]
def part2 : List (Fin 77381) := [⟨35585, by decide⟩,⟨35586, by decide⟩,⟨35587, by decide⟩,⟨35588, by decide⟩,⟨35589, by decide⟩,⟨35590, by decide⟩,⟨35591, by decide⟩,⟨35592, by decide⟩,⟨35593, by decide⟩,⟨35594, by decide⟩,⟨35595, by decide⟩,⟨35596, by decide⟩,⟨35597, by decide⟩,⟨35598, by decide⟩,⟨35599, by decide⟩,⟨35600, by decide⟩]
def part3 : List (Fin 77381) := [⟨35601, by decide⟩,⟨35602, by decide⟩,⟨35603, by decide⟩,⟨35604, by decide⟩,⟨35605, by decide⟩,⟨35606, by decide⟩,⟨35607, by decide⟩,⟨35608, by decide⟩,⟨35609, by decide⟩,⟨35610, by decide⟩,⟨35611, by decide⟩,⟨35612, by decide⟩,⟨35613, by decide⟩,⟨35614, by decide⟩,⟨35615, by decide⟩,⟨35616, by decide⟩]
def part4 : List (Fin 77381) := [⟨35617, by decide⟩,⟨35618, by decide⟩,⟨35619, by decide⟩,⟨35620, by decide⟩,⟨35621, by decide⟩,⟨35622, by decide⟩,⟨35623, by decide⟩,⟨35624, by decide⟩,⟨35625, by decide⟩,⟨35626, by decide⟩,⟨35627, by decide⟩,⟨35628, by decide⟩,⟨35629, by decide⟩,⟨35630, by decide⟩,⟨35631, by decide⟩,⟨35632, by decide⟩]
def part5 : List (Fin 77381) := [⟨35633, by decide⟩,⟨35634, by decide⟩,⟨35635, by decide⟩,⟨35636, by decide⟩,⟨35637, by decide⟩,⟨35638, by decide⟩,⟨35639, by decide⟩,⟨35640, by decide⟩,⟨35641, by decide⟩,⟨35642, by decide⟩,⟨35643, by decide⟩,⟨35644, by decide⟩,⟨35645, by decide⟩,⟨35646, by decide⟩,⟨35647, by decide⟩,⟨35648, by decide⟩]
def part6 : List (Fin 77381) := [⟨35649, by decide⟩,⟨35650, by decide⟩,⟨35651, by decide⟩,⟨35652, by decide⟩,⟨35653, by decide⟩,⟨35654, by decide⟩,⟨35655, by decide⟩,⟨35656, by decide⟩,⟨35657, by decide⟩,⟨35658, by decide⟩,⟨35659, by decide⟩,⟨35660, by decide⟩,⟨35661, by decide⟩,⟨35662, by decide⟩,⟨35663, by decide⟩,⟨35664, by decide⟩]
def part7 : List (Fin 77381) := [⟨35665, by decide⟩,⟨35666, by decide⟩,⟨35667, by decide⟩,⟨35668, by decide⟩,⟨35669, by decide⟩,⟨35670, by decide⟩,⟨35671, by decide⟩,⟨35672, by decide⟩,⟨35673, by decide⟩,⟨35674, by decide⟩,⟨35675, by decide⟩,⟨35676, by decide⟩,⟨35677, by decide⟩,⟨35678, by decide⟩,⟨35679, by decide⟩,⟨35680, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 35553 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 35553 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_35553
