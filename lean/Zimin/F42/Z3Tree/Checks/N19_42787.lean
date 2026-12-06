import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_42787`: IDs 42787 … 42914

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 42787 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_42787
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨42787, by decide⟩,⟨42788, by decide⟩,⟨42789, by decide⟩,⟨42790, by decide⟩,⟨42791, by decide⟩,⟨42792, by decide⟩,⟨42793, by decide⟩,⟨42794, by decide⟩,⟨42795, by decide⟩,⟨42796, by decide⟩,⟨42797, by decide⟩,⟨42798, by decide⟩,⟨42799, by decide⟩,⟨42800, by decide⟩,⟨42801, by decide⟩,⟨42802, by decide⟩]
def part1 : List (Fin 77381) := [⟨42803, by decide⟩,⟨42804, by decide⟩,⟨42805, by decide⟩,⟨42806, by decide⟩,⟨42807, by decide⟩,⟨42808, by decide⟩,⟨42809, by decide⟩,⟨42810, by decide⟩,⟨42811, by decide⟩,⟨42812, by decide⟩,⟨42813, by decide⟩,⟨42814, by decide⟩,⟨42815, by decide⟩,⟨42816, by decide⟩,⟨42817, by decide⟩,⟨42818, by decide⟩]
def part2 : List (Fin 77381) := [⟨42819, by decide⟩,⟨42820, by decide⟩,⟨42821, by decide⟩,⟨42822, by decide⟩,⟨42823, by decide⟩,⟨42824, by decide⟩,⟨42825, by decide⟩,⟨42826, by decide⟩,⟨42827, by decide⟩,⟨42828, by decide⟩,⟨42829, by decide⟩,⟨42830, by decide⟩,⟨42831, by decide⟩,⟨42832, by decide⟩,⟨42833, by decide⟩,⟨42834, by decide⟩]
def part3 : List (Fin 77381) := [⟨42835, by decide⟩,⟨42836, by decide⟩,⟨42837, by decide⟩,⟨42838, by decide⟩,⟨42839, by decide⟩,⟨42840, by decide⟩,⟨42841, by decide⟩,⟨42842, by decide⟩,⟨42843, by decide⟩,⟨42844, by decide⟩,⟨42845, by decide⟩,⟨42846, by decide⟩,⟨42847, by decide⟩,⟨42848, by decide⟩,⟨42849, by decide⟩,⟨42850, by decide⟩]
def part4 : List (Fin 77381) := [⟨42851, by decide⟩,⟨42852, by decide⟩,⟨42853, by decide⟩,⟨42854, by decide⟩,⟨42855, by decide⟩,⟨42856, by decide⟩,⟨42857, by decide⟩,⟨42858, by decide⟩,⟨42859, by decide⟩,⟨42860, by decide⟩,⟨42861, by decide⟩,⟨42862, by decide⟩,⟨42863, by decide⟩,⟨42864, by decide⟩,⟨42865, by decide⟩,⟨42866, by decide⟩]
def part5 : List (Fin 77381) := [⟨42867, by decide⟩,⟨42868, by decide⟩,⟨42869, by decide⟩,⟨42870, by decide⟩,⟨42871, by decide⟩,⟨42872, by decide⟩,⟨42873, by decide⟩,⟨42874, by decide⟩,⟨42875, by decide⟩,⟨42876, by decide⟩,⟨42877, by decide⟩,⟨42878, by decide⟩,⟨42879, by decide⟩,⟨42880, by decide⟩,⟨42881, by decide⟩,⟨42882, by decide⟩]
def part6 : List (Fin 77381) := [⟨42883, by decide⟩,⟨42884, by decide⟩,⟨42885, by decide⟩,⟨42886, by decide⟩,⟨42887, by decide⟩,⟨42888, by decide⟩,⟨42889, by decide⟩,⟨42890, by decide⟩,⟨42891, by decide⟩,⟨42892, by decide⟩,⟨42893, by decide⟩,⟨42894, by decide⟩,⟨42895, by decide⟩,⟨42896, by decide⟩,⟨42897, by decide⟩,⟨42898, by decide⟩]
def part7 : List (Fin 77381) := [⟨42899, by decide⟩,⟨42900, by decide⟩,⟨42901, by decide⟩,⟨42902, by decide⟩,⟨42903, by decide⟩,⟨42904, by decide⟩,⟨42905, by decide⟩,⟨42906, by decide⟩,⟨42907, by decide⟩,⟨42908, by decide⟩,⟨42909, by decide⟩,⟨42910, by decide⟩,⟨42911, by decide⟩,⟨42912, by decide⟩,⟨42913, by decide⟩,⟨42914, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 42787 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 42787 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_42787
