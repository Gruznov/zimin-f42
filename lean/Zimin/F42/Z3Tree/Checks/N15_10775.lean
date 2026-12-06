import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_10775`: IDs 10775 … 10902

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 10775 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_10775
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨10775, by decide⟩,⟨10776, by decide⟩,⟨10777, by decide⟩,⟨10778, by decide⟩,⟨10779, by decide⟩,⟨10780, by decide⟩,⟨10781, by decide⟩,⟨10782, by decide⟩,⟨10783, by decide⟩,⟨10784, by decide⟩,⟨10785, by decide⟩,⟨10786, by decide⟩,⟨10787, by decide⟩,⟨10788, by decide⟩,⟨10789, by decide⟩,⟨10790, by decide⟩]
def part1 : List (Fin 77381) := [⟨10791, by decide⟩,⟨10792, by decide⟩,⟨10793, by decide⟩,⟨10794, by decide⟩,⟨10795, by decide⟩,⟨10796, by decide⟩,⟨10797, by decide⟩,⟨10798, by decide⟩,⟨10799, by decide⟩,⟨10800, by decide⟩,⟨10801, by decide⟩,⟨10802, by decide⟩,⟨10803, by decide⟩,⟨10804, by decide⟩,⟨10805, by decide⟩,⟨10806, by decide⟩]
def part2 : List (Fin 77381) := [⟨10807, by decide⟩,⟨10808, by decide⟩,⟨10809, by decide⟩,⟨10810, by decide⟩,⟨10811, by decide⟩,⟨10812, by decide⟩,⟨10813, by decide⟩,⟨10814, by decide⟩,⟨10815, by decide⟩,⟨10816, by decide⟩,⟨10817, by decide⟩,⟨10818, by decide⟩,⟨10819, by decide⟩,⟨10820, by decide⟩,⟨10821, by decide⟩,⟨10822, by decide⟩]
def part3 : List (Fin 77381) := [⟨10823, by decide⟩,⟨10824, by decide⟩,⟨10825, by decide⟩,⟨10826, by decide⟩,⟨10827, by decide⟩,⟨10828, by decide⟩,⟨10829, by decide⟩,⟨10830, by decide⟩,⟨10831, by decide⟩,⟨10832, by decide⟩,⟨10833, by decide⟩,⟨10834, by decide⟩,⟨10835, by decide⟩,⟨10836, by decide⟩,⟨10837, by decide⟩,⟨10838, by decide⟩]
def part4 : List (Fin 77381) := [⟨10839, by decide⟩,⟨10840, by decide⟩,⟨10841, by decide⟩,⟨10842, by decide⟩,⟨10843, by decide⟩,⟨10844, by decide⟩,⟨10845, by decide⟩,⟨10846, by decide⟩,⟨10847, by decide⟩,⟨10848, by decide⟩,⟨10849, by decide⟩,⟨10850, by decide⟩,⟨10851, by decide⟩,⟨10852, by decide⟩,⟨10853, by decide⟩,⟨10854, by decide⟩]
def part5 : List (Fin 77381) := [⟨10855, by decide⟩,⟨10856, by decide⟩,⟨10857, by decide⟩,⟨10858, by decide⟩,⟨10859, by decide⟩,⟨10860, by decide⟩,⟨10861, by decide⟩,⟨10862, by decide⟩,⟨10863, by decide⟩,⟨10864, by decide⟩,⟨10865, by decide⟩,⟨10866, by decide⟩,⟨10867, by decide⟩,⟨10868, by decide⟩,⟨10869, by decide⟩,⟨10870, by decide⟩]
def part6 : List (Fin 77381) := [⟨10871, by decide⟩,⟨10872, by decide⟩,⟨10873, by decide⟩,⟨10874, by decide⟩,⟨10875, by decide⟩,⟨10876, by decide⟩,⟨10877, by decide⟩,⟨10878, by decide⟩,⟨10879, by decide⟩,⟨10880, by decide⟩,⟨10881, by decide⟩,⟨10882, by decide⟩,⟨10883, by decide⟩,⟨10884, by decide⟩,⟨10885, by decide⟩,⟨10886, by decide⟩]
def part7 : List (Fin 77381) := [⟨10887, by decide⟩,⟨10888, by decide⟩,⟨10889, by decide⟩,⟨10890, by decide⟩,⟨10891, by decide⟩,⟨10892, by decide⟩,⟨10893, by decide⟩,⟨10894, by decide⟩,⟨10895, by decide⟩,⟨10896, by decide⟩,⟨10897, by decide⟩,⟨10898, by decide⟩,⟨10899, by decide⟩,⟨10900, by decide⟩,⟨10901, by decide⟩,⟨10902, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 10775 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 10775 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_10775
