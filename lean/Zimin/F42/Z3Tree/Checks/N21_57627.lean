import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_57627`: IDs 57627 … 57754

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 57627 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_57627
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨57627, by decide⟩,⟨57628, by decide⟩,⟨57629, by decide⟩,⟨57630, by decide⟩,⟨57631, by decide⟩,⟨57632, by decide⟩,⟨57633, by decide⟩,⟨57634, by decide⟩,⟨57635, by decide⟩,⟨57636, by decide⟩,⟨57637, by decide⟩,⟨57638, by decide⟩,⟨57639, by decide⟩,⟨57640, by decide⟩,⟨57641, by decide⟩,⟨57642, by decide⟩]
def part1 : List (Fin 77381) := [⟨57643, by decide⟩,⟨57644, by decide⟩,⟨57645, by decide⟩,⟨57646, by decide⟩,⟨57647, by decide⟩,⟨57648, by decide⟩,⟨57649, by decide⟩,⟨57650, by decide⟩,⟨57651, by decide⟩,⟨57652, by decide⟩,⟨57653, by decide⟩,⟨57654, by decide⟩,⟨57655, by decide⟩,⟨57656, by decide⟩,⟨57657, by decide⟩,⟨57658, by decide⟩]
def part2 : List (Fin 77381) := [⟨57659, by decide⟩,⟨57660, by decide⟩,⟨57661, by decide⟩,⟨57662, by decide⟩,⟨57663, by decide⟩,⟨57664, by decide⟩,⟨57665, by decide⟩,⟨57666, by decide⟩,⟨57667, by decide⟩,⟨57668, by decide⟩,⟨57669, by decide⟩,⟨57670, by decide⟩,⟨57671, by decide⟩,⟨57672, by decide⟩,⟨57673, by decide⟩,⟨57674, by decide⟩]
def part3 : List (Fin 77381) := [⟨57675, by decide⟩,⟨57676, by decide⟩,⟨57677, by decide⟩,⟨57678, by decide⟩,⟨57679, by decide⟩,⟨57680, by decide⟩,⟨57681, by decide⟩,⟨57682, by decide⟩,⟨57683, by decide⟩,⟨57684, by decide⟩,⟨57685, by decide⟩,⟨57686, by decide⟩,⟨57687, by decide⟩,⟨57688, by decide⟩,⟨57689, by decide⟩,⟨57690, by decide⟩]
def part4 : List (Fin 77381) := [⟨57691, by decide⟩,⟨57692, by decide⟩,⟨57693, by decide⟩,⟨57694, by decide⟩,⟨57695, by decide⟩,⟨57696, by decide⟩,⟨57697, by decide⟩,⟨57698, by decide⟩,⟨57699, by decide⟩,⟨57700, by decide⟩,⟨57701, by decide⟩,⟨57702, by decide⟩,⟨57703, by decide⟩,⟨57704, by decide⟩,⟨57705, by decide⟩,⟨57706, by decide⟩]
def part5 : List (Fin 77381) := [⟨57707, by decide⟩,⟨57708, by decide⟩,⟨57709, by decide⟩,⟨57710, by decide⟩,⟨57711, by decide⟩,⟨57712, by decide⟩,⟨57713, by decide⟩,⟨57714, by decide⟩,⟨57715, by decide⟩,⟨57716, by decide⟩,⟨57717, by decide⟩,⟨57718, by decide⟩,⟨57719, by decide⟩,⟨57720, by decide⟩,⟨57721, by decide⟩,⟨57722, by decide⟩]
def part6 : List (Fin 77381) := [⟨57723, by decide⟩,⟨57724, by decide⟩,⟨57725, by decide⟩,⟨57726, by decide⟩,⟨57727, by decide⟩,⟨57728, by decide⟩,⟨57729, by decide⟩,⟨57730, by decide⟩,⟨57731, by decide⟩,⟨57732, by decide⟩,⟨57733, by decide⟩,⟨57734, by decide⟩,⟨57735, by decide⟩,⟨57736, by decide⟩,⟨57737, by decide⟩,⟨57738, by decide⟩]
def part7 : List (Fin 77381) := [⟨57739, by decide⟩,⟨57740, by decide⟩,⟨57741, by decide⟩,⟨57742, by decide⟩,⟨57743, by decide⟩,⟨57744, by decide⟩,⟨57745, by decide⟩,⟨57746, by decide⟩,⟨57747, by decide⟩,⟨57748, by decide⟩,⟨57749, by decide⟩,⟨57750, by decide⟩,⟨57751, by decide⟩,⟨57752, by decide⟩,⟨57753, by decide⟩,⟨57754, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 57627 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 57627 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_57627
