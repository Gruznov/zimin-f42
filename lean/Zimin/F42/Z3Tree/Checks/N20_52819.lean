import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_52819`: IDs 52819 … 52946

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 52819 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_52819
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨52819, by decide⟩,⟨52820, by decide⟩,⟨52821, by decide⟩,⟨52822, by decide⟩,⟨52823, by decide⟩,⟨52824, by decide⟩,⟨52825, by decide⟩,⟨52826, by decide⟩,⟨52827, by decide⟩,⟨52828, by decide⟩,⟨52829, by decide⟩,⟨52830, by decide⟩,⟨52831, by decide⟩,⟨52832, by decide⟩,⟨52833, by decide⟩,⟨52834, by decide⟩]
def part1 : List (Fin 77381) := [⟨52835, by decide⟩,⟨52836, by decide⟩,⟨52837, by decide⟩,⟨52838, by decide⟩,⟨52839, by decide⟩,⟨52840, by decide⟩,⟨52841, by decide⟩,⟨52842, by decide⟩,⟨52843, by decide⟩,⟨52844, by decide⟩,⟨52845, by decide⟩,⟨52846, by decide⟩,⟨52847, by decide⟩,⟨52848, by decide⟩,⟨52849, by decide⟩,⟨52850, by decide⟩]
def part2 : List (Fin 77381) := [⟨52851, by decide⟩,⟨52852, by decide⟩,⟨52853, by decide⟩,⟨52854, by decide⟩,⟨52855, by decide⟩,⟨52856, by decide⟩,⟨52857, by decide⟩,⟨52858, by decide⟩,⟨52859, by decide⟩,⟨52860, by decide⟩,⟨52861, by decide⟩,⟨52862, by decide⟩,⟨52863, by decide⟩,⟨52864, by decide⟩,⟨52865, by decide⟩,⟨52866, by decide⟩]
def part3 : List (Fin 77381) := [⟨52867, by decide⟩,⟨52868, by decide⟩,⟨52869, by decide⟩,⟨52870, by decide⟩,⟨52871, by decide⟩,⟨52872, by decide⟩,⟨52873, by decide⟩,⟨52874, by decide⟩,⟨52875, by decide⟩,⟨52876, by decide⟩,⟨52877, by decide⟩,⟨52878, by decide⟩,⟨52879, by decide⟩,⟨52880, by decide⟩,⟨52881, by decide⟩,⟨52882, by decide⟩]
def part4 : List (Fin 77381) := [⟨52883, by decide⟩,⟨52884, by decide⟩,⟨52885, by decide⟩,⟨52886, by decide⟩,⟨52887, by decide⟩,⟨52888, by decide⟩,⟨52889, by decide⟩,⟨52890, by decide⟩,⟨52891, by decide⟩,⟨52892, by decide⟩,⟨52893, by decide⟩,⟨52894, by decide⟩,⟨52895, by decide⟩,⟨52896, by decide⟩,⟨52897, by decide⟩,⟨52898, by decide⟩]
def part5 : List (Fin 77381) := [⟨52899, by decide⟩,⟨52900, by decide⟩,⟨52901, by decide⟩,⟨52902, by decide⟩,⟨52903, by decide⟩,⟨52904, by decide⟩,⟨52905, by decide⟩,⟨52906, by decide⟩,⟨52907, by decide⟩,⟨52908, by decide⟩,⟨52909, by decide⟩,⟨52910, by decide⟩,⟨52911, by decide⟩,⟨52912, by decide⟩,⟨52913, by decide⟩,⟨52914, by decide⟩]
def part6 : List (Fin 77381) := [⟨52915, by decide⟩,⟨52916, by decide⟩,⟨52917, by decide⟩,⟨52918, by decide⟩,⟨52919, by decide⟩,⟨52920, by decide⟩,⟨52921, by decide⟩,⟨52922, by decide⟩,⟨52923, by decide⟩,⟨52924, by decide⟩,⟨52925, by decide⟩,⟨52926, by decide⟩,⟨52927, by decide⟩,⟨52928, by decide⟩,⟨52929, by decide⟩,⟨52930, by decide⟩]
def part7 : List (Fin 77381) := [⟨52931, by decide⟩,⟨52932, by decide⟩,⟨52933, by decide⟩,⟨52934, by decide⟩,⟨52935, by decide⟩,⟨52936, by decide⟩,⟨52937, by decide⟩,⟨52938, by decide⟩,⟨52939, by decide⟩,⟨52940, by decide⟩,⟨52941, by decide⟩,⟨52942, by decide⟩,⟨52943, by decide⟩,⟨52944, by decide⟩,⟨52945, by decide⟩,⟨52946, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 52819 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 52819 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_52819
