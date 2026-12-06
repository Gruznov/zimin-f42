import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_34785`: IDs 34785 … 34912

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 34785 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_34785
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨34785, by decide⟩,⟨34786, by decide⟩,⟨34787, by decide⟩,⟨34788, by decide⟩,⟨34789, by decide⟩,⟨34790, by decide⟩,⟨34791, by decide⟩,⟨34792, by decide⟩,⟨34793, by decide⟩,⟨34794, by decide⟩,⟨34795, by decide⟩,⟨34796, by decide⟩,⟨34797, by decide⟩,⟨34798, by decide⟩,⟨34799, by decide⟩,⟨34800, by decide⟩]
def part1 : List (Fin 77381) := [⟨34801, by decide⟩,⟨34802, by decide⟩,⟨34803, by decide⟩,⟨34804, by decide⟩,⟨34805, by decide⟩,⟨34806, by decide⟩,⟨34807, by decide⟩,⟨34808, by decide⟩,⟨34809, by decide⟩,⟨34810, by decide⟩,⟨34811, by decide⟩,⟨34812, by decide⟩,⟨34813, by decide⟩,⟨34814, by decide⟩,⟨34815, by decide⟩,⟨34816, by decide⟩]
def part2 : List (Fin 77381) := [⟨34817, by decide⟩,⟨34818, by decide⟩,⟨34819, by decide⟩,⟨34820, by decide⟩,⟨34821, by decide⟩,⟨34822, by decide⟩,⟨34823, by decide⟩,⟨34824, by decide⟩,⟨34825, by decide⟩,⟨34826, by decide⟩,⟨34827, by decide⟩,⟨34828, by decide⟩,⟨34829, by decide⟩,⟨34830, by decide⟩,⟨34831, by decide⟩,⟨34832, by decide⟩]
def part3 : List (Fin 77381) := [⟨34833, by decide⟩,⟨34834, by decide⟩,⟨34835, by decide⟩,⟨34836, by decide⟩,⟨34837, by decide⟩,⟨34838, by decide⟩,⟨34839, by decide⟩,⟨34840, by decide⟩,⟨34841, by decide⟩,⟨34842, by decide⟩,⟨34843, by decide⟩,⟨34844, by decide⟩,⟨34845, by decide⟩,⟨34846, by decide⟩,⟨34847, by decide⟩,⟨34848, by decide⟩]
def part4 : List (Fin 77381) := [⟨34849, by decide⟩,⟨34850, by decide⟩,⟨34851, by decide⟩,⟨34852, by decide⟩,⟨34853, by decide⟩,⟨34854, by decide⟩,⟨34855, by decide⟩,⟨34856, by decide⟩,⟨34857, by decide⟩,⟨34858, by decide⟩,⟨34859, by decide⟩,⟨34860, by decide⟩,⟨34861, by decide⟩,⟨34862, by decide⟩,⟨34863, by decide⟩,⟨34864, by decide⟩]
def part5 : List (Fin 77381) := [⟨34865, by decide⟩,⟨34866, by decide⟩,⟨34867, by decide⟩,⟨34868, by decide⟩,⟨34869, by decide⟩,⟨34870, by decide⟩,⟨34871, by decide⟩,⟨34872, by decide⟩,⟨34873, by decide⟩,⟨34874, by decide⟩,⟨34875, by decide⟩,⟨34876, by decide⟩,⟨34877, by decide⟩,⟨34878, by decide⟩,⟨34879, by decide⟩,⟨34880, by decide⟩]
def part6 : List (Fin 77381) := [⟨34881, by decide⟩,⟨34882, by decide⟩,⟨34883, by decide⟩,⟨34884, by decide⟩,⟨34885, by decide⟩,⟨34886, by decide⟩,⟨34887, by decide⟩,⟨34888, by decide⟩,⟨34889, by decide⟩,⟨34890, by decide⟩,⟨34891, by decide⟩,⟨34892, by decide⟩,⟨34893, by decide⟩,⟨34894, by decide⟩,⟨34895, by decide⟩,⟨34896, by decide⟩]
def part7 : List (Fin 77381) := [⟨34897, by decide⟩,⟨34898, by decide⟩,⟨34899, by decide⟩,⟨34900, by decide⟩,⟨34901, by decide⟩,⟨34902, by decide⟩,⟨34903, by decide⟩,⟨34904, by decide⟩,⟨34905, by decide⟩,⟨34906, by decide⟩,⟨34907, by decide⟩,⟨34908, by decide⟩,⟨34909, by decide⟩,⟨34910, by decide⟩,⟨34911, by decide⟩,⟨34912, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 34785 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 34785 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_34785
