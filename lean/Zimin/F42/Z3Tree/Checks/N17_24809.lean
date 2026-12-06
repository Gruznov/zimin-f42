import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_24809`: IDs 24809 … 24936

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 24809 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_24809
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨24809, by decide⟩,⟨24810, by decide⟩,⟨24811, by decide⟩,⟨24812, by decide⟩,⟨24813, by decide⟩,⟨24814, by decide⟩,⟨24815, by decide⟩,⟨24816, by decide⟩,⟨24817, by decide⟩,⟨24818, by decide⟩,⟨24819, by decide⟩,⟨24820, by decide⟩,⟨24821, by decide⟩,⟨24822, by decide⟩,⟨24823, by decide⟩,⟨24824, by decide⟩]
def part1 : List (Fin 77381) := [⟨24825, by decide⟩,⟨24826, by decide⟩,⟨24827, by decide⟩,⟨24828, by decide⟩,⟨24829, by decide⟩,⟨24830, by decide⟩,⟨24831, by decide⟩,⟨24832, by decide⟩,⟨24833, by decide⟩,⟨24834, by decide⟩,⟨24835, by decide⟩,⟨24836, by decide⟩,⟨24837, by decide⟩,⟨24838, by decide⟩,⟨24839, by decide⟩,⟨24840, by decide⟩]
def part2 : List (Fin 77381) := [⟨24841, by decide⟩,⟨24842, by decide⟩,⟨24843, by decide⟩,⟨24844, by decide⟩,⟨24845, by decide⟩,⟨24846, by decide⟩,⟨24847, by decide⟩,⟨24848, by decide⟩,⟨24849, by decide⟩,⟨24850, by decide⟩,⟨24851, by decide⟩,⟨24852, by decide⟩,⟨24853, by decide⟩,⟨24854, by decide⟩,⟨24855, by decide⟩,⟨24856, by decide⟩]
def part3 : List (Fin 77381) := [⟨24857, by decide⟩,⟨24858, by decide⟩,⟨24859, by decide⟩,⟨24860, by decide⟩,⟨24861, by decide⟩,⟨24862, by decide⟩,⟨24863, by decide⟩,⟨24864, by decide⟩,⟨24865, by decide⟩,⟨24866, by decide⟩,⟨24867, by decide⟩,⟨24868, by decide⟩,⟨24869, by decide⟩,⟨24870, by decide⟩,⟨24871, by decide⟩,⟨24872, by decide⟩]
def part4 : List (Fin 77381) := [⟨24873, by decide⟩,⟨24874, by decide⟩,⟨24875, by decide⟩,⟨24876, by decide⟩,⟨24877, by decide⟩,⟨24878, by decide⟩,⟨24879, by decide⟩,⟨24880, by decide⟩,⟨24881, by decide⟩,⟨24882, by decide⟩,⟨24883, by decide⟩,⟨24884, by decide⟩,⟨24885, by decide⟩,⟨24886, by decide⟩,⟨24887, by decide⟩,⟨24888, by decide⟩]
def part5 : List (Fin 77381) := [⟨24889, by decide⟩,⟨24890, by decide⟩,⟨24891, by decide⟩,⟨24892, by decide⟩,⟨24893, by decide⟩,⟨24894, by decide⟩,⟨24895, by decide⟩,⟨24896, by decide⟩,⟨24897, by decide⟩,⟨24898, by decide⟩,⟨24899, by decide⟩,⟨24900, by decide⟩,⟨24901, by decide⟩,⟨24902, by decide⟩,⟨24903, by decide⟩,⟨24904, by decide⟩]
def part6 : List (Fin 77381) := [⟨24905, by decide⟩,⟨24906, by decide⟩,⟨24907, by decide⟩,⟨24908, by decide⟩,⟨24909, by decide⟩,⟨24910, by decide⟩,⟨24911, by decide⟩,⟨24912, by decide⟩,⟨24913, by decide⟩,⟨24914, by decide⟩,⟨24915, by decide⟩,⟨24916, by decide⟩,⟨24917, by decide⟩,⟨24918, by decide⟩,⟨24919, by decide⟩,⟨24920, by decide⟩]
def part7 : List (Fin 77381) := [⟨24921, by decide⟩,⟨24922, by decide⟩,⟨24923, by decide⟩,⟨24924, by decide⟩,⟨24925, by decide⟩,⟨24926, by decide⟩,⟨24927, by decide⟩,⟨24928, by decide⟩,⟨24929, by decide⟩,⟨24930, by decide⟩,⟨24931, by decide⟩,⟨24932, by decide⟩,⟨24933, by decide⟩,⟨24934, by decide⟩,⟨24935, by decide⟩,⟨24936, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 24809 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 24809 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_24809
