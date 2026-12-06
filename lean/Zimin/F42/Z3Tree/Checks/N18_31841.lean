import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_31841`: IDs 31841 … 31968

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 31841 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_31841
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨31841, by decide⟩,⟨31842, by decide⟩,⟨31843, by decide⟩,⟨31844, by decide⟩,⟨31845, by decide⟩,⟨31846, by decide⟩,⟨31847, by decide⟩,⟨31848, by decide⟩,⟨31849, by decide⟩,⟨31850, by decide⟩,⟨31851, by decide⟩,⟨31852, by decide⟩,⟨31853, by decide⟩,⟨31854, by decide⟩,⟨31855, by decide⟩,⟨31856, by decide⟩]
def part1 : List (Fin 77381) := [⟨31857, by decide⟩,⟨31858, by decide⟩,⟨31859, by decide⟩,⟨31860, by decide⟩,⟨31861, by decide⟩,⟨31862, by decide⟩,⟨31863, by decide⟩,⟨31864, by decide⟩,⟨31865, by decide⟩,⟨31866, by decide⟩,⟨31867, by decide⟩,⟨31868, by decide⟩,⟨31869, by decide⟩,⟨31870, by decide⟩,⟨31871, by decide⟩,⟨31872, by decide⟩]
def part2 : List (Fin 77381) := [⟨31873, by decide⟩,⟨31874, by decide⟩,⟨31875, by decide⟩,⟨31876, by decide⟩,⟨31877, by decide⟩,⟨31878, by decide⟩,⟨31879, by decide⟩,⟨31880, by decide⟩,⟨31881, by decide⟩,⟨31882, by decide⟩,⟨31883, by decide⟩,⟨31884, by decide⟩,⟨31885, by decide⟩,⟨31886, by decide⟩,⟨31887, by decide⟩,⟨31888, by decide⟩]
def part3 : List (Fin 77381) := [⟨31889, by decide⟩,⟨31890, by decide⟩,⟨31891, by decide⟩,⟨31892, by decide⟩,⟨31893, by decide⟩,⟨31894, by decide⟩,⟨31895, by decide⟩,⟨31896, by decide⟩,⟨31897, by decide⟩,⟨31898, by decide⟩,⟨31899, by decide⟩,⟨31900, by decide⟩,⟨31901, by decide⟩,⟨31902, by decide⟩,⟨31903, by decide⟩,⟨31904, by decide⟩]
def part4 : List (Fin 77381) := [⟨31905, by decide⟩,⟨31906, by decide⟩,⟨31907, by decide⟩,⟨31908, by decide⟩,⟨31909, by decide⟩,⟨31910, by decide⟩,⟨31911, by decide⟩,⟨31912, by decide⟩,⟨31913, by decide⟩,⟨31914, by decide⟩,⟨31915, by decide⟩,⟨31916, by decide⟩,⟨31917, by decide⟩,⟨31918, by decide⟩,⟨31919, by decide⟩,⟨31920, by decide⟩]
def part5 : List (Fin 77381) := [⟨31921, by decide⟩,⟨31922, by decide⟩,⟨31923, by decide⟩,⟨31924, by decide⟩,⟨31925, by decide⟩,⟨31926, by decide⟩,⟨31927, by decide⟩,⟨31928, by decide⟩,⟨31929, by decide⟩,⟨31930, by decide⟩,⟨31931, by decide⟩,⟨31932, by decide⟩,⟨31933, by decide⟩,⟨31934, by decide⟩,⟨31935, by decide⟩,⟨31936, by decide⟩]
def part6 : List (Fin 77381) := [⟨31937, by decide⟩,⟨31938, by decide⟩,⟨31939, by decide⟩,⟨31940, by decide⟩,⟨31941, by decide⟩,⟨31942, by decide⟩,⟨31943, by decide⟩,⟨31944, by decide⟩,⟨31945, by decide⟩,⟨31946, by decide⟩,⟨31947, by decide⟩,⟨31948, by decide⟩,⟨31949, by decide⟩,⟨31950, by decide⟩,⟨31951, by decide⟩,⟨31952, by decide⟩]
def part7 : List (Fin 77381) := [⟨31953, by decide⟩,⟨31954, by decide⟩,⟨31955, by decide⟩,⟨31956, by decide⟩,⟨31957, by decide⟩,⟨31958, by decide⟩,⟨31959, by decide⟩,⟨31960, by decide⟩,⟨31961, by decide⟩,⟨31962, by decide⟩,⟨31963, by decide⟩,⟨31964, by decide⟩,⟨31965, by decide⟩,⟨31966, by decide⟩,⟨31967, by decide⟩,⟨31968, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 31841 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 31841 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_31841
