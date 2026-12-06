import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_10647`: IDs 10647 … 10774

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 10647 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_10647
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨10647, by decide⟩,⟨10648, by decide⟩,⟨10649, by decide⟩,⟨10650, by decide⟩,⟨10651, by decide⟩,⟨10652, by decide⟩,⟨10653, by decide⟩,⟨10654, by decide⟩,⟨10655, by decide⟩,⟨10656, by decide⟩,⟨10657, by decide⟩,⟨10658, by decide⟩,⟨10659, by decide⟩,⟨10660, by decide⟩,⟨10661, by decide⟩,⟨10662, by decide⟩]
def part1 : List (Fin 77381) := [⟨10663, by decide⟩,⟨10664, by decide⟩,⟨10665, by decide⟩,⟨10666, by decide⟩,⟨10667, by decide⟩,⟨10668, by decide⟩,⟨10669, by decide⟩,⟨10670, by decide⟩,⟨10671, by decide⟩,⟨10672, by decide⟩,⟨10673, by decide⟩,⟨10674, by decide⟩,⟨10675, by decide⟩,⟨10676, by decide⟩,⟨10677, by decide⟩,⟨10678, by decide⟩]
def part2 : List (Fin 77381) := [⟨10679, by decide⟩,⟨10680, by decide⟩,⟨10681, by decide⟩,⟨10682, by decide⟩,⟨10683, by decide⟩,⟨10684, by decide⟩,⟨10685, by decide⟩,⟨10686, by decide⟩,⟨10687, by decide⟩,⟨10688, by decide⟩,⟨10689, by decide⟩,⟨10690, by decide⟩,⟨10691, by decide⟩,⟨10692, by decide⟩,⟨10693, by decide⟩,⟨10694, by decide⟩]
def part3 : List (Fin 77381) := [⟨10695, by decide⟩,⟨10696, by decide⟩,⟨10697, by decide⟩,⟨10698, by decide⟩,⟨10699, by decide⟩,⟨10700, by decide⟩,⟨10701, by decide⟩,⟨10702, by decide⟩,⟨10703, by decide⟩,⟨10704, by decide⟩,⟨10705, by decide⟩,⟨10706, by decide⟩,⟨10707, by decide⟩,⟨10708, by decide⟩,⟨10709, by decide⟩,⟨10710, by decide⟩]
def part4 : List (Fin 77381) := [⟨10711, by decide⟩,⟨10712, by decide⟩,⟨10713, by decide⟩,⟨10714, by decide⟩,⟨10715, by decide⟩,⟨10716, by decide⟩,⟨10717, by decide⟩,⟨10718, by decide⟩,⟨10719, by decide⟩,⟨10720, by decide⟩,⟨10721, by decide⟩,⟨10722, by decide⟩,⟨10723, by decide⟩,⟨10724, by decide⟩,⟨10725, by decide⟩,⟨10726, by decide⟩]
def part5 : List (Fin 77381) := [⟨10727, by decide⟩,⟨10728, by decide⟩,⟨10729, by decide⟩,⟨10730, by decide⟩,⟨10731, by decide⟩,⟨10732, by decide⟩,⟨10733, by decide⟩,⟨10734, by decide⟩,⟨10735, by decide⟩,⟨10736, by decide⟩,⟨10737, by decide⟩,⟨10738, by decide⟩,⟨10739, by decide⟩,⟨10740, by decide⟩,⟨10741, by decide⟩,⟨10742, by decide⟩]
def part6 : List (Fin 77381) := [⟨10743, by decide⟩,⟨10744, by decide⟩,⟨10745, by decide⟩,⟨10746, by decide⟩,⟨10747, by decide⟩,⟨10748, by decide⟩,⟨10749, by decide⟩,⟨10750, by decide⟩,⟨10751, by decide⟩,⟨10752, by decide⟩,⟨10753, by decide⟩,⟨10754, by decide⟩,⟨10755, by decide⟩,⟨10756, by decide⟩,⟨10757, by decide⟩,⟨10758, by decide⟩]
def part7 : List (Fin 77381) := [⟨10759, by decide⟩,⟨10760, by decide⟩,⟨10761, by decide⟩,⟨10762, by decide⟩,⟨10763, by decide⟩,⟨10764, by decide⟩,⟨10765, by decide⟩,⟨10766, by decide⟩,⟨10767, by decide⟩,⟨10768, by decide⟩,⟨10769, by decide⟩,⟨10770, by decide⟩,⟨10771, by decide⟩,⟨10772, by decide⟩,⟨10773, by decide⟩,⟨10774, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 10647 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 10647 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_10647
