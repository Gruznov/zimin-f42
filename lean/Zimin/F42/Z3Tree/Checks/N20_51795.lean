import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_51795`: IDs 51795 … 51922

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 51795 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_51795
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨51795, by decide⟩,⟨51796, by decide⟩,⟨51797, by decide⟩,⟨51798, by decide⟩,⟨51799, by decide⟩,⟨51800, by decide⟩,⟨51801, by decide⟩,⟨51802, by decide⟩,⟨51803, by decide⟩,⟨51804, by decide⟩,⟨51805, by decide⟩,⟨51806, by decide⟩,⟨51807, by decide⟩,⟨51808, by decide⟩,⟨51809, by decide⟩,⟨51810, by decide⟩]
def part1 : List (Fin 77381) := [⟨51811, by decide⟩,⟨51812, by decide⟩,⟨51813, by decide⟩,⟨51814, by decide⟩,⟨51815, by decide⟩,⟨51816, by decide⟩,⟨51817, by decide⟩,⟨51818, by decide⟩,⟨51819, by decide⟩,⟨51820, by decide⟩,⟨51821, by decide⟩,⟨51822, by decide⟩,⟨51823, by decide⟩,⟨51824, by decide⟩,⟨51825, by decide⟩,⟨51826, by decide⟩]
def part2 : List (Fin 77381) := [⟨51827, by decide⟩,⟨51828, by decide⟩,⟨51829, by decide⟩,⟨51830, by decide⟩,⟨51831, by decide⟩,⟨51832, by decide⟩,⟨51833, by decide⟩,⟨51834, by decide⟩,⟨51835, by decide⟩,⟨51836, by decide⟩,⟨51837, by decide⟩,⟨51838, by decide⟩,⟨51839, by decide⟩,⟨51840, by decide⟩,⟨51841, by decide⟩,⟨51842, by decide⟩]
def part3 : List (Fin 77381) := [⟨51843, by decide⟩,⟨51844, by decide⟩,⟨51845, by decide⟩,⟨51846, by decide⟩,⟨51847, by decide⟩,⟨51848, by decide⟩,⟨51849, by decide⟩,⟨51850, by decide⟩,⟨51851, by decide⟩,⟨51852, by decide⟩,⟨51853, by decide⟩,⟨51854, by decide⟩,⟨51855, by decide⟩,⟨51856, by decide⟩,⟨51857, by decide⟩,⟨51858, by decide⟩]
def part4 : List (Fin 77381) := [⟨51859, by decide⟩,⟨51860, by decide⟩,⟨51861, by decide⟩,⟨51862, by decide⟩,⟨51863, by decide⟩,⟨51864, by decide⟩,⟨51865, by decide⟩,⟨51866, by decide⟩,⟨51867, by decide⟩,⟨51868, by decide⟩,⟨51869, by decide⟩,⟨51870, by decide⟩,⟨51871, by decide⟩,⟨51872, by decide⟩,⟨51873, by decide⟩,⟨51874, by decide⟩]
def part5 : List (Fin 77381) := [⟨51875, by decide⟩,⟨51876, by decide⟩,⟨51877, by decide⟩,⟨51878, by decide⟩,⟨51879, by decide⟩,⟨51880, by decide⟩,⟨51881, by decide⟩,⟨51882, by decide⟩,⟨51883, by decide⟩,⟨51884, by decide⟩,⟨51885, by decide⟩,⟨51886, by decide⟩,⟨51887, by decide⟩,⟨51888, by decide⟩,⟨51889, by decide⟩,⟨51890, by decide⟩]
def part6 : List (Fin 77381) := [⟨51891, by decide⟩,⟨51892, by decide⟩,⟨51893, by decide⟩,⟨51894, by decide⟩,⟨51895, by decide⟩,⟨51896, by decide⟩,⟨51897, by decide⟩,⟨51898, by decide⟩,⟨51899, by decide⟩,⟨51900, by decide⟩,⟨51901, by decide⟩,⟨51902, by decide⟩,⟨51903, by decide⟩,⟨51904, by decide⟩,⟨51905, by decide⟩,⟨51906, by decide⟩]
def part7 : List (Fin 77381) := [⟨51907, by decide⟩,⟨51908, by decide⟩,⟨51909, by decide⟩,⟨51910, by decide⟩,⟨51911, by decide⟩,⟨51912, by decide⟩,⟨51913, by decide⟩,⟨51914, by decide⟩,⟨51915, by decide⟩,⟨51916, by decide⟩,⟨51917, by decide⟩,⟨51918, by decide⟩,⟨51919, by decide⟩,⟨51920, by decide⟩,⟨51921, by decide⟩,⟨51922, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 51795 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 51795 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_51795
