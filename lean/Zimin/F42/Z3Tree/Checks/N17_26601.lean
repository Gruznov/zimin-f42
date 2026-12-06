import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_26601`: IDs 26601 … 26728

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 26601 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_26601
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨26601, by decide⟩,⟨26602, by decide⟩,⟨26603, by decide⟩,⟨26604, by decide⟩,⟨26605, by decide⟩,⟨26606, by decide⟩,⟨26607, by decide⟩,⟨26608, by decide⟩,⟨26609, by decide⟩,⟨26610, by decide⟩,⟨26611, by decide⟩,⟨26612, by decide⟩,⟨26613, by decide⟩,⟨26614, by decide⟩,⟨26615, by decide⟩,⟨26616, by decide⟩]
def part1 : List (Fin 77381) := [⟨26617, by decide⟩,⟨26618, by decide⟩,⟨26619, by decide⟩,⟨26620, by decide⟩,⟨26621, by decide⟩,⟨26622, by decide⟩,⟨26623, by decide⟩,⟨26624, by decide⟩,⟨26625, by decide⟩,⟨26626, by decide⟩,⟨26627, by decide⟩,⟨26628, by decide⟩,⟨26629, by decide⟩,⟨26630, by decide⟩,⟨26631, by decide⟩,⟨26632, by decide⟩]
def part2 : List (Fin 77381) := [⟨26633, by decide⟩,⟨26634, by decide⟩,⟨26635, by decide⟩,⟨26636, by decide⟩,⟨26637, by decide⟩,⟨26638, by decide⟩,⟨26639, by decide⟩,⟨26640, by decide⟩,⟨26641, by decide⟩,⟨26642, by decide⟩,⟨26643, by decide⟩,⟨26644, by decide⟩,⟨26645, by decide⟩,⟨26646, by decide⟩,⟨26647, by decide⟩,⟨26648, by decide⟩]
def part3 : List (Fin 77381) := [⟨26649, by decide⟩,⟨26650, by decide⟩,⟨26651, by decide⟩,⟨26652, by decide⟩,⟨26653, by decide⟩,⟨26654, by decide⟩,⟨26655, by decide⟩,⟨26656, by decide⟩,⟨26657, by decide⟩,⟨26658, by decide⟩,⟨26659, by decide⟩,⟨26660, by decide⟩,⟨26661, by decide⟩,⟨26662, by decide⟩,⟨26663, by decide⟩,⟨26664, by decide⟩]
def part4 : List (Fin 77381) := [⟨26665, by decide⟩,⟨26666, by decide⟩,⟨26667, by decide⟩,⟨26668, by decide⟩,⟨26669, by decide⟩,⟨26670, by decide⟩,⟨26671, by decide⟩,⟨26672, by decide⟩,⟨26673, by decide⟩,⟨26674, by decide⟩,⟨26675, by decide⟩,⟨26676, by decide⟩,⟨26677, by decide⟩,⟨26678, by decide⟩,⟨26679, by decide⟩,⟨26680, by decide⟩]
def part5 : List (Fin 77381) := [⟨26681, by decide⟩,⟨26682, by decide⟩,⟨26683, by decide⟩,⟨26684, by decide⟩,⟨26685, by decide⟩,⟨26686, by decide⟩,⟨26687, by decide⟩,⟨26688, by decide⟩,⟨26689, by decide⟩,⟨26690, by decide⟩,⟨26691, by decide⟩,⟨26692, by decide⟩,⟨26693, by decide⟩,⟨26694, by decide⟩,⟨26695, by decide⟩,⟨26696, by decide⟩]
def part6 : List (Fin 77381) := [⟨26697, by decide⟩,⟨26698, by decide⟩,⟨26699, by decide⟩,⟨26700, by decide⟩,⟨26701, by decide⟩,⟨26702, by decide⟩,⟨26703, by decide⟩,⟨26704, by decide⟩,⟨26705, by decide⟩,⟨26706, by decide⟩,⟨26707, by decide⟩,⟨26708, by decide⟩,⟨26709, by decide⟩,⟨26710, by decide⟩,⟨26711, by decide⟩,⟨26712, by decide⟩]
def part7 : List (Fin 77381) := [⟨26713, by decide⟩,⟨26714, by decide⟩,⟨26715, by decide⟩,⟨26716, by decide⟩,⟨26717, by decide⟩,⟨26718, by decide⟩,⟨26719, by decide⟩,⟨26720, by decide⟩,⟨26721, by decide⟩,⟨26722, by decide⟩,⟨26723, by decide⟩,⟨26724, by decide⟩,⟨26725, by decide⟩,⟨26726, by decide⟩,⟨26727, by decide⟩,⟨26728, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 26601 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 26601 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_26601
