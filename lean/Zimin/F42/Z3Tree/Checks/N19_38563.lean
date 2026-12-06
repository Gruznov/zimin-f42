import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_38563`: IDs 38563 … 38690

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 38563 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_38563
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨38563, by decide⟩,⟨38564, by decide⟩,⟨38565, by decide⟩,⟨38566, by decide⟩,⟨38567, by decide⟩,⟨38568, by decide⟩,⟨38569, by decide⟩,⟨38570, by decide⟩,⟨38571, by decide⟩,⟨38572, by decide⟩,⟨38573, by decide⟩,⟨38574, by decide⟩,⟨38575, by decide⟩,⟨38576, by decide⟩,⟨38577, by decide⟩,⟨38578, by decide⟩]
def part1 : List (Fin 77381) := [⟨38579, by decide⟩,⟨38580, by decide⟩,⟨38581, by decide⟩,⟨38582, by decide⟩,⟨38583, by decide⟩,⟨38584, by decide⟩,⟨38585, by decide⟩,⟨38586, by decide⟩,⟨38587, by decide⟩,⟨38588, by decide⟩,⟨38589, by decide⟩,⟨38590, by decide⟩,⟨38591, by decide⟩,⟨38592, by decide⟩,⟨38593, by decide⟩,⟨38594, by decide⟩]
def part2 : List (Fin 77381) := [⟨38595, by decide⟩,⟨38596, by decide⟩,⟨38597, by decide⟩,⟨38598, by decide⟩,⟨38599, by decide⟩,⟨38600, by decide⟩,⟨38601, by decide⟩,⟨38602, by decide⟩,⟨38603, by decide⟩,⟨38604, by decide⟩,⟨38605, by decide⟩,⟨38606, by decide⟩,⟨38607, by decide⟩,⟨38608, by decide⟩,⟨38609, by decide⟩,⟨38610, by decide⟩]
def part3 : List (Fin 77381) := [⟨38611, by decide⟩,⟨38612, by decide⟩,⟨38613, by decide⟩,⟨38614, by decide⟩,⟨38615, by decide⟩,⟨38616, by decide⟩,⟨38617, by decide⟩,⟨38618, by decide⟩,⟨38619, by decide⟩,⟨38620, by decide⟩,⟨38621, by decide⟩,⟨38622, by decide⟩,⟨38623, by decide⟩,⟨38624, by decide⟩,⟨38625, by decide⟩,⟨38626, by decide⟩]
def part4 : List (Fin 77381) := [⟨38627, by decide⟩,⟨38628, by decide⟩,⟨38629, by decide⟩,⟨38630, by decide⟩,⟨38631, by decide⟩,⟨38632, by decide⟩,⟨38633, by decide⟩,⟨38634, by decide⟩,⟨38635, by decide⟩,⟨38636, by decide⟩,⟨38637, by decide⟩,⟨38638, by decide⟩,⟨38639, by decide⟩,⟨38640, by decide⟩,⟨38641, by decide⟩,⟨38642, by decide⟩]
def part5 : List (Fin 77381) := [⟨38643, by decide⟩,⟨38644, by decide⟩,⟨38645, by decide⟩,⟨38646, by decide⟩,⟨38647, by decide⟩,⟨38648, by decide⟩,⟨38649, by decide⟩,⟨38650, by decide⟩,⟨38651, by decide⟩,⟨38652, by decide⟩,⟨38653, by decide⟩,⟨38654, by decide⟩,⟨38655, by decide⟩,⟨38656, by decide⟩,⟨38657, by decide⟩,⟨38658, by decide⟩]
def part6 : List (Fin 77381) := [⟨38659, by decide⟩,⟨38660, by decide⟩,⟨38661, by decide⟩,⟨38662, by decide⟩,⟨38663, by decide⟩,⟨38664, by decide⟩,⟨38665, by decide⟩,⟨38666, by decide⟩,⟨38667, by decide⟩,⟨38668, by decide⟩,⟨38669, by decide⟩,⟨38670, by decide⟩,⟨38671, by decide⟩,⟨38672, by decide⟩,⟨38673, by decide⟩,⟨38674, by decide⟩]
def part7 : List (Fin 77381) := [⟨38675, by decide⟩,⟨38676, by decide⟩,⟨38677, by decide⟩,⟨38678, by decide⟩,⟨38679, by decide⟩,⟨38680, by decide⟩,⟨38681, by decide⟩,⟨38682, by decide⟩,⟨38683, by decide⟩,⟨38684, by decide⟩,⟨38685, by decide⟩,⟨38686, by decide⟩,⟨38687, by decide⟩,⟨38688, by decide⟩,⟨38689, by decide⟩,⟨38690, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 38563 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 38563 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_38563
