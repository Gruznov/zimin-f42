import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_07727`: IDs 7727 … 7854

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 7727 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_07727
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨7727, by decide⟩,⟨7728, by decide⟩,⟨7729, by decide⟩,⟨7730, by decide⟩,⟨7731, by decide⟩,⟨7732, by decide⟩,⟨7733, by decide⟩,⟨7734, by decide⟩,⟨7735, by decide⟩,⟨7736, by decide⟩,⟨7737, by decide⟩,⟨7738, by decide⟩,⟨7739, by decide⟩,⟨7740, by decide⟩,⟨7741, by decide⟩,⟨7742, by decide⟩]
def part1 : List (Fin 77381) := [⟨7743, by decide⟩,⟨7744, by decide⟩,⟨7745, by decide⟩,⟨7746, by decide⟩,⟨7747, by decide⟩,⟨7748, by decide⟩,⟨7749, by decide⟩,⟨7750, by decide⟩,⟨7751, by decide⟩,⟨7752, by decide⟩,⟨7753, by decide⟩,⟨7754, by decide⟩,⟨7755, by decide⟩,⟨7756, by decide⟩,⟨7757, by decide⟩,⟨7758, by decide⟩]
def part2 : List (Fin 77381) := [⟨7759, by decide⟩,⟨7760, by decide⟩,⟨7761, by decide⟩,⟨7762, by decide⟩,⟨7763, by decide⟩,⟨7764, by decide⟩,⟨7765, by decide⟩,⟨7766, by decide⟩,⟨7767, by decide⟩,⟨7768, by decide⟩,⟨7769, by decide⟩,⟨7770, by decide⟩,⟨7771, by decide⟩,⟨7772, by decide⟩,⟨7773, by decide⟩,⟨7774, by decide⟩]
def part3 : List (Fin 77381) := [⟨7775, by decide⟩,⟨7776, by decide⟩,⟨7777, by decide⟩,⟨7778, by decide⟩,⟨7779, by decide⟩,⟨7780, by decide⟩,⟨7781, by decide⟩,⟨7782, by decide⟩,⟨7783, by decide⟩,⟨7784, by decide⟩,⟨7785, by decide⟩,⟨7786, by decide⟩,⟨7787, by decide⟩,⟨7788, by decide⟩,⟨7789, by decide⟩,⟨7790, by decide⟩]
def part4 : List (Fin 77381) := [⟨7791, by decide⟩,⟨7792, by decide⟩,⟨7793, by decide⟩,⟨7794, by decide⟩,⟨7795, by decide⟩,⟨7796, by decide⟩,⟨7797, by decide⟩,⟨7798, by decide⟩,⟨7799, by decide⟩,⟨7800, by decide⟩,⟨7801, by decide⟩,⟨7802, by decide⟩,⟨7803, by decide⟩,⟨7804, by decide⟩,⟨7805, by decide⟩,⟨7806, by decide⟩]
def part5 : List (Fin 77381) := [⟨7807, by decide⟩,⟨7808, by decide⟩,⟨7809, by decide⟩,⟨7810, by decide⟩,⟨7811, by decide⟩,⟨7812, by decide⟩,⟨7813, by decide⟩,⟨7814, by decide⟩,⟨7815, by decide⟩,⟨7816, by decide⟩,⟨7817, by decide⟩,⟨7818, by decide⟩,⟨7819, by decide⟩,⟨7820, by decide⟩,⟨7821, by decide⟩,⟨7822, by decide⟩]
def part6 : List (Fin 77381) := [⟨7823, by decide⟩,⟨7824, by decide⟩,⟨7825, by decide⟩,⟨7826, by decide⟩,⟨7827, by decide⟩,⟨7828, by decide⟩,⟨7829, by decide⟩,⟨7830, by decide⟩,⟨7831, by decide⟩,⟨7832, by decide⟩,⟨7833, by decide⟩,⟨7834, by decide⟩,⟨7835, by decide⟩,⟨7836, by decide⟩,⟨7837, by decide⟩,⟨7838, by decide⟩]
def part7 : List (Fin 77381) := [⟨7839, by decide⟩,⟨7840, by decide⟩,⟨7841, by decide⟩,⟨7842, by decide⟩,⟨7843, by decide⟩,⟨7844, by decide⟩,⟨7845, by decide⟩,⟨7846, by decide⟩,⟨7847, by decide⟩,⟨7848, by decide⟩,⟨7849, by decide⟩,⟨7850, by decide⟩,⟨7851, by decide⟩,⟨7852, by decide⟩,⟨7853, by decide⟩,⟨7854, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 7727 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 7727 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_07727
