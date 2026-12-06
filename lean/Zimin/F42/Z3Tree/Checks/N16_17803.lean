import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_17803`: IDs 17803 … 17930

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 17803 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_17803
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨17803, by decide⟩,⟨17804, by decide⟩,⟨17805, by decide⟩,⟨17806, by decide⟩,⟨17807, by decide⟩,⟨17808, by decide⟩,⟨17809, by decide⟩,⟨17810, by decide⟩,⟨17811, by decide⟩,⟨17812, by decide⟩,⟨17813, by decide⟩,⟨17814, by decide⟩,⟨17815, by decide⟩,⟨17816, by decide⟩,⟨17817, by decide⟩,⟨17818, by decide⟩]
def part1 : List (Fin 77381) := [⟨17819, by decide⟩,⟨17820, by decide⟩,⟨17821, by decide⟩,⟨17822, by decide⟩,⟨17823, by decide⟩,⟨17824, by decide⟩,⟨17825, by decide⟩,⟨17826, by decide⟩,⟨17827, by decide⟩,⟨17828, by decide⟩,⟨17829, by decide⟩,⟨17830, by decide⟩,⟨17831, by decide⟩,⟨17832, by decide⟩,⟨17833, by decide⟩,⟨17834, by decide⟩]
def part2 : List (Fin 77381) := [⟨17835, by decide⟩,⟨17836, by decide⟩,⟨17837, by decide⟩,⟨17838, by decide⟩,⟨17839, by decide⟩,⟨17840, by decide⟩,⟨17841, by decide⟩,⟨17842, by decide⟩,⟨17843, by decide⟩,⟨17844, by decide⟩,⟨17845, by decide⟩,⟨17846, by decide⟩,⟨17847, by decide⟩,⟨17848, by decide⟩,⟨17849, by decide⟩,⟨17850, by decide⟩]
def part3 : List (Fin 77381) := [⟨17851, by decide⟩,⟨17852, by decide⟩,⟨17853, by decide⟩,⟨17854, by decide⟩,⟨17855, by decide⟩,⟨17856, by decide⟩,⟨17857, by decide⟩,⟨17858, by decide⟩,⟨17859, by decide⟩,⟨17860, by decide⟩,⟨17861, by decide⟩,⟨17862, by decide⟩,⟨17863, by decide⟩,⟨17864, by decide⟩,⟨17865, by decide⟩,⟨17866, by decide⟩]
def part4 : List (Fin 77381) := [⟨17867, by decide⟩,⟨17868, by decide⟩,⟨17869, by decide⟩,⟨17870, by decide⟩,⟨17871, by decide⟩,⟨17872, by decide⟩,⟨17873, by decide⟩,⟨17874, by decide⟩,⟨17875, by decide⟩,⟨17876, by decide⟩,⟨17877, by decide⟩,⟨17878, by decide⟩,⟨17879, by decide⟩,⟨17880, by decide⟩,⟨17881, by decide⟩,⟨17882, by decide⟩]
def part5 : List (Fin 77381) := [⟨17883, by decide⟩,⟨17884, by decide⟩,⟨17885, by decide⟩,⟨17886, by decide⟩,⟨17887, by decide⟩,⟨17888, by decide⟩,⟨17889, by decide⟩,⟨17890, by decide⟩,⟨17891, by decide⟩,⟨17892, by decide⟩,⟨17893, by decide⟩,⟨17894, by decide⟩,⟨17895, by decide⟩,⟨17896, by decide⟩,⟨17897, by decide⟩,⟨17898, by decide⟩]
def part6 : List (Fin 77381) := [⟨17899, by decide⟩,⟨17900, by decide⟩,⟨17901, by decide⟩,⟨17902, by decide⟩,⟨17903, by decide⟩,⟨17904, by decide⟩,⟨17905, by decide⟩,⟨17906, by decide⟩,⟨17907, by decide⟩,⟨17908, by decide⟩,⟨17909, by decide⟩,⟨17910, by decide⟩,⟨17911, by decide⟩,⟨17912, by decide⟩,⟨17913, by decide⟩,⟨17914, by decide⟩]
def part7 : List (Fin 77381) := [⟨17915, by decide⟩,⟨17916, by decide⟩,⟨17917, by decide⟩,⟨17918, by decide⟩,⟨17919, by decide⟩,⟨17920, by decide⟩,⟨17921, by decide⟩,⟨17922, by decide⟩,⟨17923, by decide⟩,⟨17924, by decide⟩,⟨17925, by decide⟩,⟨17926, by decide⟩,⟨17927, by decide⟩,⟨17928, by decide⟩,⟨17929, by decide⟩,⟨17930, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 17803 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 17803 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_17803
