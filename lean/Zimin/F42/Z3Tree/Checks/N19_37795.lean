import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_37795`: IDs 37795 … 37922

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 37795 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_37795
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨37795, by decide⟩,⟨37796, by decide⟩,⟨37797, by decide⟩,⟨37798, by decide⟩,⟨37799, by decide⟩,⟨37800, by decide⟩,⟨37801, by decide⟩,⟨37802, by decide⟩,⟨37803, by decide⟩,⟨37804, by decide⟩,⟨37805, by decide⟩,⟨37806, by decide⟩,⟨37807, by decide⟩,⟨37808, by decide⟩,⟨37809, by decide⟩,⟨37810, by decide⟩]
def part1 : List (Fin 77381) := [⟨37811, by decide⟩,⟨37812, by decide⟩,⟨37813, by decide⟩,⟨37814, by decide⟩,⟨37815, by decide⟩,⟨37816, by decide⟩,⟨37817, by decide⟩,⟨37818, by decide⟩,⟨37819, by decide⟩,⟨37820, by decide⟩,⟨37821, by decide⟩,⟨37822, by decide⟩,⟨37823, by decide⟩,⟨37824, by decide⟩,⟨37825, by decide⟩,⟨37826, by decide⟩]
def part2 : List (Fin 77381) := [⟨37827, by decide⟩,⟨37828, by decide⟩,⟨37829, by decide⟩,⟨37830, by decide⟩,⟨37831, by decide⟩,⟨37832, by decide⟩,⟨37833, by decide⟩,⟨37834, by decide⟩,⟨37835, by decide⟩,⟨37836, by decide⟩,⟨37837, by decide⟩,⟨37838, by decide⟩,⟨37839, by decide⟩,⟨37840, by decide⟩,⟨37841, by decide⟩,⟨37842, by decide⟩]
def part3 : List (Fin 77381) := [⟨37843, by decide⟩,⟨37844, by decide⟩,⟨37845, by decide⟩,⟨37846, by decide⟩,⟨37847, by decide⟩,⟨37848, by decide⟩,⟨37849, by decide⟩,⟨37850, by decide⟩,⟨37851, by decide⟩,⟨37852, by decide⟩,⟨37853, by decide⟩,⟨37854, by decide⟩,⟨37855, by decide⟩,⟨37856, by decide⟩,⟨37857, by decide⟩,⟨37858, by decide⟩]
def part4 : List (Fin 77381) := [⟨37859, by decide⟩,⟨37860, by decide⟩,⟨37861, by decide⟩,⟨37862, by decide⟩,⟨37863, by decide⟩,⟨37864, by decide⟩,⟨37865, by decide⟩,⟨37866, by decide⟩,⟨37867, by decide⟩,⟨37868, by decide⟩,⟨37869, by decide⟩,⟨37870, by decide⟩,⟨37871, by decide⟩,⟨37872, by decide⟩,⟨37873, by decide⟩,⟨37874, by decide⟩]
def part5 : List (Fin 77381) := [⟨37875, by decide⟩,⟨37876, by decide⟩,⟨37877, by decide⟩,⟨37878, by decide⟩,⟨37879, by decide⟩,⟨37880, by decide⟩,⟨37881, by decide⟩,⟨37882, by decide⟩,⟨37883, by decide⟩,⟨37884, by decide⟩,⟨37885, by decide⟩,⟨37886, by decide⟩,⟨37887, by decide⟩,⟨37888, by decide⟩,⟨37889, by decide⟩,⟨37890, by decide⟩]
def part6 : List (Fin 77381) := [⟨37891, by decide⟩,⟨37892, by decide⟩,⟨37893, by decide⟩,⟨37894, by decide⟩,⟨37895, by decide⟩,⟨37896, by decide⟩,⟨37897, by decide⟩,⟨37898, by decide⟩,⟨37899, by decide⟩,⟨37900, by decide⟩,⟨37901, by decide⟩,⟨37902, by decide⟩,⟨37903, by decide⟩,⟨37904, by decide⟩,⟨37905, by decide⟩,⟨37906, by decide⟩]
def part7 : List (Fin 77381) := [⟨37907, by decide⟩,⟨37908, by decide⟩,⟨37909, by decide⟩,⟨37910, by decide⟩,⟨37911, by decide⟩,⟨37912, by decide⟩,⟨37913, by decide⟩,⟨37914, by decide⟩,⟨37915, by decide⟩,⟨37916, by decide⟩,⟨37917, by decide⟩,⟨37918, by decide⟩,⟨37919, by decide⟩,⟨37920, by decide⟩,⟨37921, by decide⟩,⟨37922, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 37795 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 37795 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_37795
