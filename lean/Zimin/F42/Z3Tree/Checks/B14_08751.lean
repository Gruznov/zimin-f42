import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_08751`: parents 8751 … 8878

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 8751 8879` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_08751
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨13057, by decide⟩, .live ⟨13058, by decide⟩),
  (.live ⟨13059, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨13060, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,false,false,false], .live ⟨13061, by decide⟩),
  (.live ⟨13062, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨13063, by decide⟩, .live ⟨13064, by decide⟩),
  (.live ⟨13065, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨13066, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨13067, by decide⟩),
  (.live ⟨13068, by decide⟩, .live ⟨13069, by decide⟩),
  (.live ⟨13070, by decide⟩, .live ⟨13071, by decide⟩),
  (.live ⟨13072, by decide⟩, .live ⟨13073, by decide⟩),
  (.live ⟨13074, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨13075, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .live ⟨13076, by decide⟩),
  (.live ⟨13077, by decide⟩, .live ⟨13078, by decide⟩),
  (.live ⟨13079, by decide⟩, .live ⟨13080, by decide⟩),
  (.live ⟨13081, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,false], .live ⟨13082, by decide⟩),
  (.live ⟨13083, by decide⟩, .live ⟨13084, by decide⟩),
  (.live ⟨13085, by decide⟩, .live ⟨13086, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨13087, by decide⟩),
  (.live ⟨13088, by decide⟩, .live ⟨13089, by decide⟩),
  (.live ⟨13090, by decide⟩, .live ⟨13091, by decide⟩),
  (.live ⟨13092, by decide⟩, .live ⟨13093, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,false], .live ⟨13094, by decide⟩),
  (.live ⟨13095, by decide⟩, .live ⟨13096, by decide⟩),
  (.live ⟨13097, by decide⟩, .live ⟨13098, by decide⟩),
  (.live ⟨13099, by decide⟩, .live ⟨13100, by decide⟩),
  (.live ⟨13101, by decide⟩, .live ⟨13102, by decide⟩),
  (.live ⟨13103, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,false], .live ⟨13104, by decide⟩),
  (.live ⟨13105, by decide⟩, .live ⟨13106, by decide⟩),
  (.live ⟨13107, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨13108, by decide⟩),
  (.live ⟨13109, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨13110, by decide⟩, .live ⟨13111, by decide⟩),
  (.live ⟨13112, by decide⟩, .live ⟨13113, by decide⟩),
  (.live ⟨13114, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,false], .live ⟨13115, by decide⟩),
  (.live ⟨13116, by decide⟩, .live ⟨13117, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨13118, by decide⟩),
  (.live ⟨13119, by decide⟩, .live ⟨13120, by decide⟩),
  (.live ⟨13121, by decide⟩, .live ⟨13122, by decide⟩),
  (.live ⟨13123, by decide⟩, .live ⟨13124, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,false], .live ⟨13125, by decide⟩),
  (.live ⟨13126, by decide⟩, .live ⟨13127, by decide⟩),
  (.live ⟨13128, by decide⟩, .live ⟨13129, by decide⟩),
  (.live ⟨13130, by decide⟩, .live ⟨13131, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨13132, by decide⟩),
  (.live ⟨13133, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨13134, by decide⟩, .live ⟨13135, by decide⟩),
  (.live ⟨13136, by decide⟩, .live ⟨13137, by decide⟩),
  (.live ⟨13138, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨13139, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨13140, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13141, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨13142, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨13143, by decide⟩),
  (.live ⟨13144, by decide⟩, .live ⟨13145, by decide⟩),
  (.live ⟨13146, by decide⟩, .live ⟨13147, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨13148, by decide⟩),
  (.live ⟨13149, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨13150, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨13151, by decide⟩, .live ⟨13152, by decide⟩),
  (.live ⟨13153, by decide⟩, .live ⟨13154, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨13155, by decide⟩),
  (.live ⟨13156, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨13157, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,false], .live ⟨13158, by decide⟩),
  (.live ⟨13159, by decide⟩, .live ⟨13160, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨13161, by decide⟩),
  (.live ⟨13162, by decide⟩, .live ⟨13163, by decide⟩),
  (.live ⟨13164, by decide⟩, .live ⟨13165, by decide⟩),
  (.live ⟨13166, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨13167, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨13168, by decide⟩),
  (.live ⟨13169, by decide⟩, .live ⟨13170, by decide⟩),
  (.live ⟨13171, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨13172, by decide⟩, .live ⟨13173, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨13174, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨13175, by decide⟩, .live ⟨13176, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨13177, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨13178, by decide⟩, .live ⟨13179, by decide⟩),
  (.live ⟨13180, by decide⟩, .live ⟨13181, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨13182, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨13183, by decide⟩),
  (.live ⟨13184, by decide⟩, .live ⟨13185, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨13186, by decide⟩),
  (.live ⟨13187, by decide⟩, .live ⟨13188, by decide⟩),
  (.live ⟨13189, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨13190, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨13191, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨13192, by decide⟩),
  (.live ⟨13193, by decide⟩, .live ⟨13194, by decide⟩),
  (.live ⟨13195, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨13196, by decide⟩, .live ⟨13197, by decide⟩),
  (.live ⟨13198, by decide⟩, .live ⟨13199, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨13200, by decide⟩),
  (.live ⟨13201, by decide⟩, .live ⟨13202, by decide⟩),
  (.live ⟨13203, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨13204, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨13205, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13206, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨13207, by decide⟩),
  (.live ⟨13208, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨13209, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨13210, by decide⟩, .live ⟨13211, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨13212, by decide⟩),
  (.live ⟨13213, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨13214, by decide⟩, .live ⟨13215, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨13216, by decide⟩),
  (.live ⟨13217, by decide⟩, .live ⟨13218, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨13219, by decide⟩, .live ⟨13220, by decide⟩),
  (.live ⟨13221, by decide⟩, .live ⟨13222, by decide⟩),
  (.live ⟨13223, by decide⟩, .live ⟨13224, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,true,false], .live ⟨13225, by decide⟩),
  (.live ⟨13226, by decide⟩, .live ⟨13227, by decide⟩),
  (.live ⟨13228, by decide⟩, .live ⟨13229, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 8751 < data.size then data[k - 8751]'h else (.missing, .missing)
def part0 : List ℕ := [8751, 8752, 8753, 8754, 8755, 8756, 8757, 8758, 8759, 8760, 8761, 8762, 8763, 8764, 8765, 8766]
def part1 : List ℕ := [8767, 8768, 8769, 8770, 8771, 8772, 8773, 8774, 8775, 8776, 8777, 8778, 8779, 8780, 8781, 8782]
def part2 : List ℕ := [8783, 8784, 8785, 8786, 8787, 8788, 8789, 8790, 8791, 8792, 8793, 8794, 8795, 8796, 8797, 8798]
def part3 : List ℕ := [8799, 8800, 8801, 8802, 8803, 8804, 8805, 8806, 8807, 8808, 8809, 8810, 8811, 8812, 8813, 8814]
def part4 : List ℕ := [8815, 8816, 8817, 8818, 8819, 8820, 8821, 8822, 8823, 8824, 8825, 8826, 8827, 8828, 8829, 8830]
def part5 : List ℕ := [8831, 8832, 8833, 8834, 8835, 8836, 8837, 8838, 8839, 8840, 8841, 8842, 8843, 8844, 8845, 8846]
def part6 : List ℕ := [8847, 8848, 8849, 8850, 8851, 8852, 8853, 8854, 8855, 8856, 8857, 8858, 8859, 8860, 8861, 8862]
def part7 : List ℕ := [8863, 8864, 8865, 8866, 8867, 8868, 8869, 8870, 8871, 8872, 8873, 8874, 8875, 8876, 8877, 8878]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 8751 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 8751 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 8751 8879 := isem_of_all desc 15115 8751 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_08751
