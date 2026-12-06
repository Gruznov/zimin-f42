import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_52563`: IDs 52563 … 52690

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 52563 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_52563
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨52563, by decide⟩,⟨52564, by decide⟩,⟨52565, by decide⟩,⟨52566, by decide⟩,⟨52567, by decide⟩,⟨52568, by decide⟩,⟨52569, by decide⟩,⟨52570, by decide⟩,⟨52571, by decide⟩,⟨52572, by decide⟩,⟨52573, by decide⟩,⟨52574, by decide⟩,⟨52575, by decide⟩,⟨52576, by decide⟩,⟨52577, by decide⟩,⟨52578, by decide⟩]
def part1 : List (Fin 77381) := [⟨52579, by decide⟩,⟨52580, by decide⟩,⟨52581, by decide⟩,⟨52582, by decide⟩,⟨52583, by decide⟩,⟨52584, by decide⟩,⟨52585, by decide⟩,⟨52586, by decide⟩,⟨52587, by decide⟩,⟨52588, by decide⟩,⟨52589, by decide⟩,⟨52590, by decide⟩,⟨52591, by decide⟩,⟨52592, by decide⟩,⟨52593, by decide⟩,⟨52594, by decide⟩]
def part2 : List (Fin 77381) := [⟨52595, by decide⟩,⟨52596, by decide⟩,⟨52597, by decide⟩,⟨52598, by decide⟩,⟨52599, by decide⟩,⟨52600, by decide⟩,⟨52601, by decide⟩,⟨52602, by decide⟩,⟨52603, by decide⟩,⟨52604, by decide⟩,⟨52605, by decide⟩,⟨52606, by decide⟩,⟨52607, by decide⟩,⟨52608, by decide⟩,⟨52609, by decide⟩,⟨52610, by decide⟩]
def part3 : List (Fin 77381) := [⟨52611, by decide⟩,⟨52612, by decide⟩,⟨52613, by decide⟩,⟨52614, by decide⟩,⟨52615, by decide⟩,⟨52616, by decide⟩,⟨52617, by decide⟩,⟨52618, by decide⟩,⟨52619, by decide⟩,⟨52620, by decide⟩,⟨52621, by decide⟩,⟨52622, by decide⟩,⟨52623, by decide⟩,⟨52624, by decide⟩,⟨52625, by decide⟩,⟨52626, by decide⟩]
def part4 : List (Fin 77381) := [⟨52627, by decide⟩,⟨52628, by decide⟩,⟨52629, by decide⟩,⟨52630, by decide⟩,⟨52631, by decide⟩,⟨52632, by decide⟩,⟨52633, by decide⟩,⟨52634, by decide⟩,⟨52635, by decide⟩,⟨52636, by decide⟩,⟨52637, by decide⟩,⟨52638, by decide⟩,⟨52639, by decide⟩,⟨52640, by decide⟩,⟨52641, by decide⟩,⟨52642, by decide⟩]
def part5 : List (Fin 77381) := [⟨52643, by decide⟩,⟨52644, by decide⟩,⟨52645, by decide⟩,⟨52646, by decide⟩,⟨52647, by decide⟩,⟨52648, by decide⟩,⟨52649, by decide⟩,⟨52650, by decide⟩,⟨52651, by decide⟩,⟨52652, by decide⟩,⟨52653, by decide⟩,⟨52654, by decide⟩,⟨52655, by decide⟩,⟨52656, by decide⟩,⟨52657, by decide⟩,⟨52658, by decide⟩]
def part6 : List (Fin 77381) := [⟨52659, by decide⟩,⟨52660, by decide⟩,⟨52661, by decide⟩,⟨52662, by decide⟩,⟨52663, by decide⟩,⟨52664, by decide⟩,⟨52665, by decide⟩,⟨52666, by decide⟩,⟨52667, by decide⟩,⟨52668, by decide⟩,⟨52669, by decide⟩,⟨52670, by decide⟩,⟨52671, by decide⟩,⟨52672, by decide⟩,⟨52673, by decide⟩,⟨52674, by decide⟩]
def part7 : List (Fin 77381) := [⟨52675, by decide⟩,⟨52676, by decide⟩,⟨52677, by decide⟩,⟨52678, by decide⟩,⟨52679, by decide⟩,⟨52680, by decide⟩,⟨52681, by decide⟩,⟨52682, by decide⟩,⟨52683, by decide⟩,⟨52684, by decide⟩,⟨52685, by decide⟩,⟨52686, by decide⟩,⟨52687, by decide⟩,⟨52688, by decide⟩,⟨52689, by decide⟩,⟨52690, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 52563 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 52563 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_52563
