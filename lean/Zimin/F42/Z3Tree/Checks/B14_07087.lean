import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_07087`: parents 7087 … 7214

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 7087 7215` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_07087
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨10757, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .live ⟨10758, by decide⟩),
  (.live ⟨10759, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨10760, by decide⟩, .live ⟨10761, by decide⟩),
  (.live ⟨10762, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨10763, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨10764, by decide⟩),
  (.live ⟨10765, by decide⟩, .live ⟨10766, by decide⟩),
  (.live ⟨10767, by decide⟩, .live ⟨10768, by decide⟩),
  (.live ⟨10769, by decide⟩, .live ⟨10770, by decide⟩),
  (.live ⟨10771, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨10772, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .live ⟨10773, by decide⟩),
  (.live ⟨10774, by decide⟩, .live ⟨10775, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨10776, by decide⟩),
  (.live ⟨10777, by decide⟩, .live ⟨10778, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨10779, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,false], .live ⟨10780, by decide⟩),
  (.live ⟨10781, by decide⟩, .live ⟨10782, by decide⟩),
  (.live ⟨10783, by decide⟩, .live ⟨10784, by decide⟩),
  (.live ⟨10785, by decide⟩, .live ⟨10786, by decide⟩),
  (.live ⟨10787, by decide⟩, .live ⟨10788, by decide⟩),
  (.live ⟨10789, by decide⟩, .live ⟨10790, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨10791, by decide⟩),
  (.live ⟨10792, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨10793, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨10794, by decide⟩),
  (.live ⟨10795, by decide⟩, .live ⟨10796, by decide⟩),
  (.live ⟨10797, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨10798, by decide⟩, .live ⟨10799, by decide⟩),
  (.live ⟨10800, by decide⟩, .live ⟨10801, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨10802, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨10803, by decide⟩),
  (.live ⟨10804, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨10805, by decide⟩, .live ⟨10806, by decide⟩),
  (.live ⟨10807, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨10808, by decide⟩, .live ⟨10809, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨10810, by decide⟩),
  (.live ⟨10811, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨10812, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨10813, by decide⟩),
  (.live ⟨10814, by decide⟩, .live ⟨10815, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨10816, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,true,false], .live ⟨10817, by decide⟩),
  (.live ⟨10818, by decide⟩, .live ⟨10819, by decide⟩),
  (.live ⟨10820, by decide⟩, .live ⟨10821, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,false,false,true,false], .live ⟨10822, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨10823, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨10824, by decide⟩),
  (.live ⟨10825, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨10826, by decide⟩, .live ⟨10827, by decide⟩),
  (.live ⟨10828, by decide⟩, .live ⟨10829, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨10830, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨10831, by decide⟩),
  (.live ⟨10832, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨10833, by decide⟩, .live ⟨10834, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨10835, by decide⟩),
  (.live ⟨10836, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨10837, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨10838, by decide⟩),
  (.live ⟨10839, by decide⟩, .live ⟨10840, by decide⟩),
  (.live ⟨10841, by decide⟩, .live ⟨10842, by decide⟩),
  (.live ⟨10843, by decide⟩, .live ⟨10844, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨10845, by decide⟩),
  (.live ⟨10846, by decide⟩, .live ⟨10847, by decide⟩),
  (.live ⟨10848, by decide⟩, .live ⟨10849, by decide⟩),
  (.live ⟨10850, by decide⟩, .live ⟨10851, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,false], .live ⟨10852, by decide⟩),
  (.live ⟨10853, by decide⟩, .live ⟨10854, by decide⟩),
  (.live ⟨10855, by decide⟩, .live ⟨10856, by decide⟩),
  (.live ⟨10857, by decide⟩, .live ⟨10858, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨10859, by decide⟩),
  (.live ⟨10860, by decide⟩, .live ⟨10861, by decide⟩),
  (.live ⟨10862, by decide⟩, .live ⟨10863, by decide⟩),
  (.live ⟨10864, by decide⟩, .live ⟨10865, by decide⟩),
  (.live ⟨10866, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨10867, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨10868, by decide⟩),
  (.live ⟨10869, by decide⟩, .live ⟨10870, by decide⟩),
  (.live ⟨10871, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨10872, by decide⟩, .live ⟨10873, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨10874, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨10875, by decide⟩),
  (.live ⟨10876, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨10877, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨10878, by decide⟩, .live ⟨10879, by decide⟩),
  (.live ⟨10880, by decide⟩, .live ⟨10881, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨10882, by decide⟩),
  (.live ⟨10883, by decide⟩, .live ⟨10884, by decide⟩),
  (.live ⟨10885, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨10886, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨10887, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨10888, by decide⟩),
  (.live ⟨10889, by decide⟩, .live ⟨10890, by decide⟩),
  (.live ⟨10891, by decide⟩, .live ⟨10892, by decide⟩),
  (.live ⟨10893, by decide⟩, .live ⟨10894, by decide⟩),
  (.live ⟨10895, by decide⟩, .live ⟨10896, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨10897, by decide⟩),
  (.live ⟨10898, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨10899, by decide⟩),
  (.live ⟨10900, by decide⟩, .live ⟨10901, by decide⟩),
  (.live ⟨10902, by decide⟩, .live ⟨10903, by decide⟩),
  (.live ⟨10904, by decide⟩, .live ⟨10905, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,true,false], .live ⟨10906, by decide⟩),
  (.live ⟨10907, by decide⟩, .live ⟨10908, by decide⟩),
  (.live ⟨10909, by decide⟩, .live ⟨10910, by decide⟩),
  (.live ⟨10911, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨10912, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨10913, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨10914, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨10915, by decide⟩),
  (.live ⟨10916, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨10917, by decide⟩, .live ⟨10918, by decide⟩),
  (.live ⟨10919, by decide⟩, .live ⟨10920, by decide⟩),
  (.live ⟨10921, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨10922, by decide⟩, .live ⟨10923, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨10924, by decide⟩),
  (.live ⟨10925, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨10926, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨10927, by decide⟩),
  (.live ⟨10928, by decide⟩, .live ⟨10929, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨10930, by decide⟩),
  (.live ⟨10931, by decide⟩, .live ⟨10932, by decide⟩),
  (.live ⟨10933, by decide⟩, .live ⟨10934, by decide⟩),
  (.live ⟨10935, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨10936, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 7087 < data.size then data[k - 7087]'h else (.missing, .missing)
def part0 : List ℕ := [7087, 7088, 7089, 7090, 7091, 7092, 7093, 7094, 7095, 7096, 7097, 7098, 7099, 7100, 7101, 7102]
def part1 : List ℕ := [7103, 7104, 7105, 7106, 7107, 7108, 7109, 7110, 7111, 7112, 7113, 7114, 7115, 7116, 7117, 7118]
def part2 : List ℕ := [7119, 7120, 7121, 7122, 7123, 7124, 7125, 7126, 7127, 7128, 7129, 7130, 7131, 7132, 7133, 7134]
def part3 : List ℕ := [7135, 7136, 7137, 7138, 7139, 7140, 7141, 7142, 7143, 7144, 7145, 7146, 7147, 7148, 7149, 7150]
def part4 : List ℕ := [7151, 7152, 7153, 7154, 7155, 7156, 7157, 7158, 7159, 7160, 7161, 7162, 7163, 7164, 7165, 7166]
def part5 : List ℕ := [7167, 7168, 7169, 7170, 7171, 7172, 7173, 7174, 7175, 7176, 7177, 7178, 7179, 7180, 7181, 7182]
def part6 : List ℕ := [7183, 7184, 7185, 7186, 7187, 7188, 7189, 7190, 7191, 7192, 7193, 7194, 7195, 7196, 7197, 7198]
def part7 : List ℕ := [7199, 7200, 7201, 7202, 7203, 7204, 7205, 7206, 7207, 7208, 7209, 7210, 7211, 7212, 7213, 7214]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 7087 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 7087 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 7087 7215 := isem_of_all desc 15115 7087 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_07087
