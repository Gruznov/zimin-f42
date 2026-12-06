import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_35809`: IDs 35809 … 35936

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 35809 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_35809
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨35809, by decide⟩,⟨35810, by decide⟩,⟨35811, by decide⟩,⟨35812, by decide⟩,⟨35813, by decide⟩,⟨35814, by decide⟩,⟨35815, by decide⟩,⟨35816, by decide⟩,⟨35817, by decide⟩,⟨35818, by decide⟩,⟨35819, by decide⟩,⟨35820, by decide⟩,⟨35821, by decide⟩,⟨35822, by decide⟩,⟨35823, by decide⟩,⟨35824, by decide⟩]
def part1 : List (Fin 77381) := [⟨35825, by decide⟩,⟨35826, by decide⟩,⟨35827, by decide⟩,⟨35828, by decide⟩,⟨35829, by decide⟩,⟨35830, by decide⟩,⟨35831, by decide⟩,⟨35832, by decide⟩,⟨35833, by decide⟩,⟨35834, by decide⟩,⟨35835, by decide⟩,⟨35836, by decide⟩,⟨35837, by decide⟩,⟨35838, by decide⟩,⟨35839, by decide⟩,⟨35840, by decide⟩]
def part2 : List (Fin 77381) := [⟨35841, by decide⟩,⟨35842, by decide⟩,⟨35843, by decide⟩,⟨35844, by decide⟩,⟨35845, by decide⟩,⟨35846, by decide⟩,⟨35847, by decide⟩,⟨35848, by decide⟩,⟨35849, by decide⟩,⟨35850, by decide⟩,⟨35851, by decide⟩,⟨35852, by decide⟩,⟨35853, by decide⟩,⟨35854, by decide⟩,⟨35855, by decide⟩,⟨35856, by decide⟩]
def part3 : List (Fin 77381) := [⟨35857, by decide⟩,⟨35858, by decide⟩,⟨35859, by decide⟩,⟨35860, by decide⟩,⟨35861, by decide⟩,⟨35862, by decide⟩,⟨35863, by decide⟩,⟨35864, by decide⟩,⟨35865, by decide⟩,⟨35866, by decide⟩,⟨35867, by decide⟩,⟨35868, by decide⟩,⟨35869, by decide⟩,⟨35870, by decide⟩,⟨35871, by decide⟩,⟨35872, by decide⟩]
def part4 : List (Fin 77381) := [⟨35873, by decide⟩,⟨35874, by decide⟩,⟨35875, by decide⟩,⟨35876, by decide⟩,⟨35877, by decide⟩,⟨35878, by decide⟩,⟨35879, by decide⟩,⟨35880, by decide⟩,⟨35881, by decide⟩,⟨35882, by decide⟩,⟨35883, by decide⟩,⟨35884, by decide⟩,⟨35885, by decide⟩,⟨35886, by decide⟩,⟨35887, by decide⟩,⟨35888, by decide⟩]
def part5 : List (Fin 77381) := [⟨35889, by decide⟩,⟨35890, by decide⟩,⟨35891, by decide⟩,⟨35892, by decide⟩,⟨35893, by decide⟩,⟨35894, by decide⟩,⟨35895, by decide⟩,⟨35896, by decide⟩,⟨35897, by decide⟩,⟨35898, by decide⟩,⟨35899, by decide⟩,⟨35900, by decide⟩,⟨35901, by decide⟩,⟨35902, by decide⟩,⟨35903, by decide⟩,⟨35904, by decide⟩]
def part6 : List (Fin 77381) := [⟨35905, by decide⟩,⟨35906, by decide⟩,⟨35907, by decide⟩,⟨35908, by decide⟩,⟨35909, by decide⟩,⟨35910, by decide⟩,⟨35911, by decide⟩,⟨35912, by decide⟩,⟨35913, by decide⟩,⟨35914, by decide⟩,⟨35915, by decide⟩,⟨35916, by decide⟩,⟨35917, by decide⟩,⟨35918, by decide⟩,⟨35919, by decide⟩,⟨35920, by decide⟩]
def part7 : List (Fin 77381) := [⟨35921, by decide⟩,⟨35922, by decide⟩,⟨35923, by decide⟩,⟨35924, by decide⟩,⟨35925, by decide⟩,⟨35926, by decide⟩,⟨35927, by decide⟩,⟨35928, by decide⟩,⟨35929, by decide⟩,⟨35930, by decide⟩,⟨35931, by decide⟩,⟨35932, by decide⟩,⟨35933, by decide⟩,⟨35934, by decide⟩,⟨35935, by decide⟩,⟨35936, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 35809 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 35809 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_35809
