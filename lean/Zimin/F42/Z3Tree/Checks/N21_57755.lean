import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_57755`: IDs 57755 … 57882

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 57755 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_57755
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨57755, by decide⟩,⟨57756, by decide⟩,⟨57757, by decide⟩,⟨57758, by decide⟩,⟨57759, by decide⟩,⟨57760, by decide⟩,⟨57761, by decide⟩,⟨57762, by decide⟩,⟨57763, by decide⟩,⟨57764, by decide⟩,⟨57765, by decide⟩,⟨57766, by decide⟩,⟨57767, by decide⟩,⟨57768, by decide⟩,⟨57769, by decide⟩,⟨57770, by decide⟩]
def part1 : List (Fin 77381) := [⟨57771, by decide⟩,⟨57772, by decide⟩,⟨57773, by decide⟩,⟨57774, by decide⟩,⟨57775, by decide⟩,⟨57776, by decide⟩,⟨57777, by decide⟩,⟨57778, by decide⟩,⟨57779, by decide⟩,⟨57780, by decide⟩,⟨57781, by decide⟩,⟨57782, by decide⟩,⟨57783, by decide⟩,⟨57784, by decide⟩,⟨57785, by decide⟩,⟨57786, by decide⟩]
def part2 : List (Fin 77381) := [⟨57787, by decide⟩,⟨57788, by decide⟩,⟨57789, by decide⟩,⟨57790, by decide⟩,⟨57791, by decide⟩,⟨57792, by decide⟩,⟨57793, by decide⟩,⟨57794, by decide⟩,⟨57795, by decide⟩,⟨57796, by decide⟩,⟨57797, by decide⟩,⟨57798, by decide⟩,⟨57799, by decide⟩,⟨57800, by decide⟩,⟨57801, by decide⟩,⟨57802, by decide⟩]
def part3 : List (Fin 77381) := [⟨57803, by decide⟩,⟨57804, by decide⟩,⟨57805, by decide⟩,⟨57806, by decide⟩,⟨57807, by decide⟩,⟨57808, by decide⟩,⟨57809, by decide⟩,⟨57810, by decide⟩,⟨57811, by decide⟩,⟨57812, by decide⟩,⟨57813, by decide⟩,⟨57814, by decide⟩,⟨57815, by decide⟩,⟨57816, by decide⟩,⟨57817, by decide⟩,⟨57818, by decide⟩]
def part4 : List (Fin 77381) := [⟨57819, by decide⟩,⟨57820, by decide⟩,⟨57821, by decide⟩,⟨57822, by decide⟩,⟨57823, by decide⟩,⟨57824, by decide⟩,⟨57825, by decide⟩,⟨57826, by decide⟩,⟨57827, by decide⟩,⟨57828, by decide⟩,⟨57829, by decide⟩,⟨57830, by decide⟩,⟨57831, by decide⟩,⟨57832, by decide⟩,⟨57833, by decide⟩,⟨57834, by decide⟩]
def part5 : List (Fin 77381) := [⟨57835, by decide⟩,⟨57836, by decide⟩,⟨57837, by decide⟩,⟨57838, by decide⟩,⟨57839, by decide⟩,⟨57840, by decide⟩,⟨57841, by decide⟩,⟨57842, by decide⟩,⟨57843, by decide⟩,⟨57844, by decide⟩,⟨57845, by decide⟩,⟨57846, by decide⟩,⟨57847, by decide⟩,⟨57848, by decide⟩,⟨57849, by decide⟩,⟨57850, by decide⟩]
def part6 : List (Fin 77381) := [⟨57851, by decide⟩,⟨57852, by decide⟩,⟨57853, by decide⟩,⟨57854, by decide⟩,⟨57855, by decide⟩,⟨57856, by decide⟩,⟨57857, by decide⟩,⟨57858, by decide⟩,⟨57859, by decide⟩,⟨57860, by decide⟩,⟨57861, by decide⟩,⟨57862, by decide⟩,⟨57863, by decide⟩,⟨57864, by decide⟩,⟨57865, by decide⟩,⟨57866, by decide⟩]
def part7 : List (Fin 77381) := [⟨57867, by decide⟩,⟨57868, by decide⟩,⟨57869, by decide⟩,⟨57870, by decide⟩,⟨57871, by decide⟩,⟨57872, by decide⟩,⟨57873, by decide⟩,⟨57874, by decide⟩,⟨57875, by decide⟩,⟨57876, by decide⟩,⟨57877, by decide⟩,⟨57878, by decide⟩,⟨57879, by decide⟩,⟨57880, by decide⟩,⟨57881, by decide⟩,⟨57882, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 57755 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 57755 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_57755
