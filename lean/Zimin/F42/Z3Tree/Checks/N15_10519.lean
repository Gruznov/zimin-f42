import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_10519`: IDs 10519 … 10646

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 10519 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_10519
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨10519, by decide⟩,⟨10520, by decide⟩,⟨10521, by decide⟩,⟨10522, by decide⟩,⟨10523, by decide⟩,⟨10524, by decide⟩,⟨10525, by decide⟩,⟨10526, by decide⟩,⟨10527, by decide⟩,⟨10528, by decide⟩,⟨10529, by decide⟩,⟨10530, by decide⟩,⟨10531, by decide⟩,⟨10532, by decide⟩,⟨10533, by decide⟩,⟨10534, by decide⟩]
def part1 : List (Fin 77381) := [⟨10535, by decide⟩,⟨10536, by decide⟩,⟨10537, by decide⟩,⟨10538, by decide⟩,⟨10539, by decide⟩,⟨10540, by decide⟩,⟨10541, by decide⟩,⟨10542, by decide⟩,⟨10543, by decide⟩,⟨10544, by decide⟩,⟨10545, by decide⟩,⟨10546, by decide⟩,⟨10547, by decide⟩,⟨10548, by decide⟩,⟨10549, by decide⟩,⟨10550, by decide⟩]
def part2 : List (Fin 77381) := [⟨10551, by decide⟩,⟨10552, by decide⟩,⟨10553, by decide⟩,⟨10554, by decide⟩,⟨10555, by decide⟩,⟨10556, by decide⟩,⟨10557, by decide⟩,⟨10558, by decide⟩,⟨10559, by decide⟩,⟨10560, by decide⟩,⟨10561, by decide⟩,⟨10562, by decide⟩,⟨10563, by decide⟩,⟨10564, by decide⟩,⟨10565, by decide⟩,⟨10566, by decide⟩]
def part3 : List (Fin 77381) := [⟨10567, by decide⟩,⟨10568, by decide⟩,⟨10569, by decide⟩,⟨10570, by decide⟩,⟨10571, by decide⟩,⟨10572, by decide⟩,⟨10573, by decide⟩,⟨10574, by decide⟩,⟨10575, by decide⟩,⟨10576, by decide⟩,⟨10577, by decide⟩,⟨10578, by decide⟩,⟨10579, by decide⟩,⟨10580, by decide⟩,⟨10581, by decide⟩,⟨10582, by decide⟩]
def part4 : List (Fin 77381) := [⟨10583, by decide⟩,⟨10584, by decide⟩,⟨10585, by decide⟩,⟨10586, by decide⟩,⟨10587, by decide⟩,⟨10588, by decide⟩,⟨10589, by decide⟩,⟨10590, by decide⟩,⟨10591, by decide⟩,⟨10592, by decide⟩,⟨10593, by decide⟩,⟨10594, by decide⟩,⟨10595, by decide⟩,⟨10596, by decide⟩,⟨10597, by decide⟩,⟨10598, by decide⟩]
def part5 : List (Fin 77381) := [⟨10599, by decide⟩,⟨10600, by decide⟩,⟨10601, by decide⟩,⟨10602, by decide⟩,⟨10603, by decide⟩,⟨10604, by decide⟩,⟨10605, by decide⟩,⟨10606, by decide⟩,⟨10607, by decide⟩,⟨10608, by decide⟩,⟨10609, by decide⟩,⟨10610, by decide⟩,⟨10611, by decide⟩,⟨10612, by decide⟩,⟨10613, by decide⟩,⟨10614, by decide⟩]
def part6 : List (Fin 77381) := [⟨10615, by decide⟩,⟨10616, by decide⟩,⟨10617, by decide⟩,⟨10618, by decide⟩,⟨10619, by decide⟩,⟨10620, by decide⟩,⟨10621, by decide⟩,⟨10622, by decide⟩,⟨10623, by decide⟩,⟨10624, by decide⟩,⟨10625, by decide⟩,⟨10626, by decide⟩,⟨10627, by decide⟩,⟨10628, by decide⟩,⟨10629, by decide⟩,⟨10630, by decide⟩]
def part7 : List (Fin 77381) := [⟨10631, by decide⟩,⟨10632, by decide⟩,⟨10633, by decide⟩,⟨10634, by decide⟩,⟨10635, by decide⟩,⟨10636, by decide⟩,⟨10637, by decide⟩,⟨10638, by decide⟩,⟨10639, by decide⟩,⟨10640, by decide⟩,⟨10641, by decide⟩,⟨10642, by decide⟩,⟨10643, by decide⟩,⟨10644, by decide⟩,⟨10645, by decide⟩,⟨10646, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 10519 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 10519 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_10519
