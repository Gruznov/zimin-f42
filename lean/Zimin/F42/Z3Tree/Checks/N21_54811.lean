import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_54811`: IDs 54811 … 54938

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 54811 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_54811
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨54811, by decide⟩,⟨54812, by decide⟩,⟨54813, by decide⟩,⟨54814, by decide⟩,⟨54815, by decide⟩,⟨54816, by decide⟩,⟨54817, by decide⟩,⟨54818, by decide⟩,⟨54819, by decide⟩,⟨54820, by decide⟩,⟨54821, by decide⟩,⟨54822, by decide⟩,⟨54823, by decide⟩,⟨54824, by decide⟩,⟨54825, by decide⟩,⟨54826, by decide⟩]
def part1 : List (Fin 77381) := [⟨54827, by decide⟩,⟨54828, by decide⟩,⟨54829, by decide⟩,⟨54830, by decide⟩,⟨54831, by decide⟩,⟨54832, by decide⟩,⟨54833, by decide⟩,⟨54834, by decide⟩,⟨54835, by decide⟩,⟨54836, by decide⟩,⟨54837, by decide⟩,⟨54838, by decide⟩,⟨54839, by decide⟩,⟨54840, by decide⟩,⟨54841, by decide⟩,⟨54842, by decide⟩]
def part2 : List (Fin 77381) := [⟨54843, by decide⟩,⟨54844, by decide⟩,⟨54845, by decide⟩,⟨54846, by decide⟩,⟨54847, by decide⟩,⟨54848, by decide⟩,⟨54849, by decide⟩,⟨54850, by decide⟩,⟨54851, by decide⟩,⟨54852, by decide⟩,⟨54853, by decide⟩,⟨54854, by decide⟩,⟨54855, by decide⟩,⟨54856, by decide⟩,⟨54857, by decide⟩,⟨54858, by decide⟩]
def part3 : List (Fin 77381) := [⟨54859, by decide⟩,⟨54860, by decide⟩,⟨54861, by decide⟩,⟨54862, by decide⟩,⟨54863, by decide⟩,⟨54864, by decide⟩,⟨54865, by decide⟩,⟨54866, by decide⟩,⟨54867, by decide⟩,⟨54868, by decide⟩,⟨54869, by decide⟩,⟨54870, by decide⟩,⟨54871, by decide⟩,⟨54872, by decide⟩,⟨54873, by decide⟩,⟨54874, by decide⟩]
def part4 : List (Fin 77381) := [⟨54875, by decide⟩,⟨54876, by decide⟩,⟨54877, by decide⟩,⟨54878, by decide⟩,⟨54879, by decide⟩,⟨54880, by decide⟩,⟨54881, by decide⟩,⟨54882, by decide⟩,⟨54883, by decide⟩,⟨54884, by decide⟩,⟨54885, by decide⟩,⟨54886, by decide⟩,⟨54887, by decide⟩,⟨54888, by decide⟩,⟨54889, by decide⟩,⟨54890, by decide⟩]
def part5 : List (Fin 77381) := [⟨54891, by decide⟩,⟨54892, by decide⟩,⟨54893, by decide⟩,⟨54894, by decide⟩,⟨54895, by decide⟩,⟨54896, by decide⟩,⟨54897, by decide⟩,⟨54898, by decide⟩,⟨54899, by decide⟩,⟨54900, by decide⟩,⟨54901, by decide⟩,⟨54902, by decide⟩,⟨54903, by decide⟩,⟨54904, by decide⟩,⟨54905, by decide⟩,⟨54906, by decide⟩]
def part6 : List (Fin 77381) := [⟨54907, by decide⟩,⟨54908, by decide⟩,⟨54909, by decide⟩,⟨54910, by decide⟩,⟨54911, by decide⟩,⟨54912, by decide⟩,⟨54913, by decide⟩,⟨54914, by decide⟩,⟨54915, by decide⟩,⟨54916, by decide⟩,⟨54917, by decide⟩,⟨54918, by decide⟩,⟨54919, by decide⟩,⟨54920, by decide⟩,⟨54921, by decide⟩,⟨54922, by decide⟩]
def part7 : List (Fin 77381) := [⟨54923, by decide⟩,⟨54924, by decide⟩,⟨54925, by decide⟩,⟨54926, by decide⟩,⟨54927, by decide⟩,⟨54928, by decide⟩,⟨54929, by decide⟩,⟨54930, by decide⟩,⟨54931, by decide⟩,⟨54932, by decide⟩,⟨54933, by decide⟩,⟨54934, by decide⟩,⟨54935, by decide⟩,⟨54936, by decide⟩,⟨54937, by decide⟩,⟨54938, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 54811 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 54811 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_54811
