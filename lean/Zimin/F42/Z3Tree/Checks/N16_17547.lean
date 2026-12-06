import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_17547`: IDs 17547 … 17674

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 17547 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_17547
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨17547, by decide⟩,⟨17548, by decide⟩,⟨17549, by decide⟩,⟨17550, by decide⟩,⟨17551, by decide⟩,⟨17552, by decide⟩,⟨17553, by decide⟩,⟨17554, by decide⟩,⟨17555, by decide⟩,⟨17556, by decide⟩,⟨17557, by decide⟩,⟨17558, by decide⟩,⟨17559, by decide⟩,⟨17560, by decide⟩,⟨17561, by decide⟩,⟨17562, by decide⟩]
def part1 : List (Fin 77381) := [⟨17563, by decide⟩,⟨17564, by decide⟩,⟨17565, by decide⟩,⟨17566, by decide⟩,⟨17567, by decide⟩,⟨17568, by decide⟩,⟨17569, by decide⟩,⟨17570, by decide⟩,⟨17571, by decide⟩,⟨17572, by decide⟩,⟨17573, by decide⟩,⟨17574, by decide⟩,⟨17575, by decide⟩,⟨17576, by decide⟩,⟨17577, by decide⟩,⟨17578, by decide⟩]
def part2 : List (Fin 77381) := [⟨17579, by decide⟩,⟨17580, by decide⟩,⟨17581, by decide⟩,⟨17582, by decide⟩,⟨17583, by decide⟩,⟨17584, by decide⟩,⟨17585, by decide⟩,⟨17586, by decide⟩,⟨17587, by decide⟩,⟨17588, by decide⟩,⟨17589, by decide⟩,⟨17590, by decide⟩,⟨17591, by decide⟩,⟨17592, by decide⟩,⟨17593, by decide⟩,⟨17594, by decide⟩]
def part3 : List (Fin 77381) := [⟨17595, by decide⟩,⟨17596, by decide⟩,⟨17597, by decide⟩,⟨17598, by decide⟩,⟨17599, by decide⟩,⟨17600, by decide⟩,⟨17601, by decide⟩,⟨17602, by decide⟩,⟨17603, by decide⟩,⟨17604, by decide⟩,⟨17605, by decide⟩,⟨17606, by decide⟩,⟨17607, by decide⟩,⟨17608, by decide⟩,⟨17609, by decide⟩,⟨17610, by decide⟩]
def part4 : List (Fin 77381) := [⟨17611, by decide⟩,⟨17612, by decide⟩,⟨17613, by decide⟩,⟨17614, by decide⟩,⟨17615, by decide⟩,⟨17616, by decide⟩,⟨17617, by decide⟩,⟨17618, by decide⟩,⟨17619, by decide⟩,⟨17620, by decide⟩,⟨17621, by decide⟩,⟨17622, by decide⟩,⟨17623, by decide⟩,⟨17624, by decide⟩,⟨17625, by decide⟩,⟨17626, by decide⟩]
def part5 : List (Fin 77381) := [⟨17627, by decide⟩,⟨17628, by decide⟩,⟨17629, by decide⟩,⟨17630, by decide⟩,⟨17631, by decide⟩,⟨17632, by decide⟩,⟨17633, by decide⟩,⟨17634, by decide⟩,⟨17635, by decide⟩,⟨17636, by decide⟩,⟨17637, by decide⟩,⟨17638, by decide⟩,⟨17639, by decide⟩,⟨17640, by decide⟩,⟨17641, by decide⟩,⟨17642, by decide⟩]
def part6 : List (Fin 77381) := [⟨17643, by decide⟩,⟨17644, by decide⟩,⟨17645, by decide⟩,⟨17646, by decide⟩,⟨17647, by decide⟩,⟨17648, by decide⟩,⟨17649, by decide⟩,⟨17650, by decide⟩,⟨17651, by decide⟩,⟨17652, by decide⟩,⟨17653, by decide⟩,⟨17654, by decide⟩,⟨17655, by decide⟩,⟨17656, by decide⟩,⟨17657, by decide⟩,⟨17658, by decide⟩]
def part7 : List (Fin 77381) := [⟨17659, by decide⟩,⟨17660, by decide⟩,⟨17661, by decide⟩,⟨17662, by decide⟩,⟨17663, by decide⟩,⟨17664, by decide⟩,⟨17665, by decide⟩,⟨17666, by decide⟩,⟨17667, by decide⟩,⟨17668, by decide⟩,⟨17669, by decide⟩,⟨17670, by decide⟩,⟨17671, by decide⟩,⟨17672, by decide⟩,⟨17673, by decide⟩,⟨17674, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 17547 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 17547 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_17547
