import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_53843`: IDs 53843 … 53970

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 53843 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_53843
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨53843, by decide⟩,⟨53844, by decide⟩,⟨53845, by decide⟩,⟨53846, by decide⟩,⟨53847, by decide⟩,⟨53848, by decide⟩,⟨53849, by decide⟩,⟨53850, by decide⟩,⟨53851, by decide⟩,⟨53852, by decide⟩,⟨53853, by decide⟩,⟨53854, by decide⟩,⟨53855, by decide⟩,⟨53856, by decide⟩,⟨53857, by decide⟩,⟨53858, by decide⟩]
def part1 : List (Fin 77381) := [⟨53859, by decide⟩,⟨53860, by decide⟩,⟨53861, by decide⟩,⟨53862, by decide⟩,⟨53863, by decide⟩,⟨53864, by decide⟩,⟨53865, by decide⟩,⟨53866, by decide⟩,⟨53867, by decide⟩,⟨53868, by decide⟩,⟨53869, by decide⟩,⟨53870, by decide⟩,⟨53871, by decide⟩,⟨53872, by decide⟩,⟨53873, by decide⟩,⟨53874, by decide⟩]
def part2 : List (Fin 77381) := [⟨53875, by decide⟩,⟨53876, by decide⟩,⟨53877, by decide⟩,⟨53878, by decide⟩,⟨53879, by decide⟩,⟨53880, by decide⟩,⟨53881, by decide⟩,⟨53882, by decide⟩,⟨53883, by decide⟩,⟨53884, by decide⟩,⟨53885, by decide⟩,⟨53886, by decide⟩,⟨53887, by decide⟩,⟨53888, by decide⟩,⟨53889, by decide⟩,⟨53890, by decide⟩]
def part3 : List (Fin 77381) := [⟨53891, by decide⟩,⟨53892, by decide⟩,⟨53893, by decide⟩,⟨53894, by decide⟩,⟨53895, by decide⟩,⟨53896, by decide⟩,⟨53897, by decide⟩,⟨53898, by decide⟩,⟨53899, by decide⟩,⟨53900, by decide⟩,⟨53901, by decide⟩,⟨53902, by decide⟩,⟨53903, by decide⟩,⟨53904, by decide⟩,⟨53905, by decide⟩,⟨53906, by decide⟩]
def part4 : List (Fin 77381) := [⟨53907, by decide⟩,⟨53908, by decide⟩,⟨53909, by decide⟩,⟨53910, by decide⟩,⟨53911, by decide⟩,⟨53912, by decide⟩,⟨53913, by decide⟩,⟨53914, by decide⟩,⟨53915, by decide⟩,⟨53916, by decide⟩,⟨53917, by decide⟩,⟨53918, by decide⟩,⟨53919, by decide⟩,⟨53920, by decide⟩,⟨53921, by decide⟩,⟨53922, by decide⟩]
def part5 : List (Fin 77381) := [⟨53923, by decide⟩,⟨53924, by decide⟩,⟨53925, by decide⟩,⟨53926, by decide⟩,⟨53927, by decide⟩,⟨53928, by decide⟩,⟨53929, by decide⟩,⟨53930, by decide⟩,⟨53931, by decide⟩,⟨53932, by decide⟩,⟨53933, by decide⟩,⟨53934, by decide⟩,⟨53935, by decide⟩,⟨53936, by decide⟩,⟨53937, by decide⟩,⟨53938, by decide⟩]
def part6 : List (Fin 77381) := [⟨53939, by decide⟩,⟨53940, by decide⟩,⟨53941, by decide⟩,⟨53942, by decide⟩,⟨53943, by decide⟩,⟨53944, by decide⟩,⟨53945, by decide⟩,⟨53946, by decide⟩,⟨53947, by decide⟩,⟨53948, by decide⟩,⟨53949, by decide⟩,⟨53950, by decide⟩,⟨53951, by decide⟩,⟨53952, by decide⟩,⟨53953, by decide⟩,⟨53954, by decide⟩]
def part7 : List (Fin 77381) := [⟨53955, by decide⟩,⟨53956, by decide⟩,⟨53957, by decide⟩,⟨53958, by decide⟩,⟨53959, by decide⟩,⟨53960, by decide⟩,⟨53961, by decide⟩,⟨53962, by decide⟩,⟨53963, by decide⟩,⟨53964, by decide⟩,⟨53965, by decide⟩,⟨53966, by decide⟩,⟨53967, by decide⟩,⟨53968, by decide⟩,⟨53969, by decide⟩,⟨53970, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 53843 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 53843 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_53843
