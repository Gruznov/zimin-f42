import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_21609`: IDs 21609 … 21736

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 21609 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_21609
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨21609, by decide⟩,⟨21610, by decide⟩,⟨21611, by decide⟩,⟨21612, by decide⟩,⟨21613, by decide⟩,⟨21614, by decide⟩,⟨21615, by decide⟩,⟨21616, by decide⟩,⟨21617, by decide⟩,⟨21618, by decide⟩,⟨21619, by decide⟩,⟨21620, by decide⟩,⟨21621, by decide⟩,⟨21622, by decide⟩,⟨21623, by decide⟩,⟨21624, by decide⟩]
def part1 : List (Fin 77381) := [⟨21625, by decide⟩,⟨21626, by decide⟩,⟨21627, by decide⟩,⟨21628, by decide⟩,⟨21629, by decide⟩,⟨21630, by decide⟩,⟨21631, by decide⟩,⟨21632, by decide⟩,⟨21633, by decide⟩,⟨21634, by decide⟩,⟨21635, by decide⟩,⟨21636, by decide⟩,⟨21637, by decide⟩,⟨21638, by decide⟩,⟨21639, by decide⟩,⟨21640, by decide⟩]
def part2 : List (Fin 77381) := [⟨21641, by decide⟩,⟨21642, by decide⟩,⟨21643, by decide⟩,⟨21644, by decide⟩,⟨21645, by decide⟩,⟨21646, by decide⟩,⟨21647, by decide⟩,⟨21648, by decide⟩,⟨21649, by decide⟩,⟨21650, by decide⟩,⟨21651, by decide⟩,⟨21652, by decide⟩,⟨21653, by decide⟩,⟨21654, by decide⟩,⟨21655, by decide⟩,⟨21656, by decide⟩]
def part3 : List (Fin 77381) := [⟨21657, by decide⟩,⟨21658, by decide⟩,⟨21659, by decide⟩,⟨21660, by decide⟩,⟨21661, by decide⟩,⟨21662, by decide⟩,⟨21663, by decide⟩,⟨21664, by decide⟩,⟨21665, by decide⟩,⟨21666, by decide⟩,⟨21667, by decide⟩,⟨21668, by decide⟩,⟨21669, by decide⟩,⟨21670, by decide⟩,⟨21671, by decide⟩,⟨21672, by decide⟩]
def part4 : List (Fin 77381) := [⟨21673, by decide⟩,⟨21674, by decide⟩,⟨21675, by decide⟩,⟨21676, by decide⟩,⟨21677, by decide⟩,⟨21678, by decide⟩,⟨21679, by decide⟩,⟨21680, by decide⟩,⟨21681, by decide⟩,⟨21682, by decide⟩,⟨21683, by decide⟩,⟨21684, by decide⟩,⟨21685, by decide⟩,⟨21686, by decide⟩,⟨21687, by decide⟩,⟨21688, by decide⟩]
def part5 : List (Fin 77381) := [⟨21689, by decide⟩,⟨21690, by decide⟩,⟨21691, by decide⟩,⟨21692, by decide⟩,⟨21693, by decide⟩,⟨21694, by decide⟩,⟨21695, by decide⟩,⟨21696, by decide⟩,⟨21697, by decide⟩,⟨21698, by decide⟩,⟨21699, by decide⟩,⟨21700, by decide⟩,⟨21701, by decide⟩,⟨21702, by decide⟩,⟨21703, by decide⟩,⟨21704, by decide⟩]
def part6 : List (Fin 77381) := [⟨21705, by decide⟩,⟨21706, by decide⟩,⟨21707, by decide⟩,⟨21708, by decide⟩,⟨21709, by decide⟩,⟨21710, by decide⟩,⟨21711, by decide⟩,⟨21712, by decide⟩,⟨21713, by decide⟩,⟨21714, by decide⟩,⟨21715, by decide⟩,⟨21716, by decide⟩,⟨21717, by decide⟩,⟨21718, by decide⟩,⟨21719, by decide⟩,⟨21720, by decide⟩]
def part7 : List (Fin 77381) := [⟨21721, by decide⟩,⟨21722, by decide⟩,⟨21723, by decide⟩,⟨21724, by decide⟩,⟨21725, by decide⟩,⟨21726, by decide⟩,⟨21727, by decide⟩,⟨21728, by decide⟩,⟨21729, by decide⟩,⟨21730, by decide⟩,⟨21731, by decide⟩,⟨21732, by decide⟩,⟨21733, by decide⟩,⟨21734, by decide⟩,⟨21735, by decide⟩,⟨21736, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 21609 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 21609 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_21609
