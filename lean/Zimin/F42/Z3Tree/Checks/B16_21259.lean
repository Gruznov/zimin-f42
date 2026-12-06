import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_21259`: parents 21259 … 21352

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 6 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 21259 21353` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_21259
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨28780, by decide⟩, .live ⟨28781, by decide⟩),
  (.live ⟨28782, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨28783, by decide⟩),
  (.live ⟨28784, by decide⟩, .live ⟨28785, by decide⟩),
  (.live ⟨28786, by decide⟩, .live ⟨28787, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨28788, by decide⟩),
  (.live ⟨28789, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨28790, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨28791, by decide⟩),
  (.live ⟨28792, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,true,false,false,true,true,true]),
  (.live ⟨28793, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨28794, by decide⟩),
  (.live ⟨28795, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨28796, by decide⟩),
  (.live ⟨28797, by decide⟩, .live ⟨28798, by decide⟩),
  (.live ⟨28799, by decide⟩, .live ⟨28800, by decide⟩),
  (.live ⟨28801, by decide⟩, .live ⟨28802, by decide⟩),
  (.live ⟨28803, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨28804, by decide⟩),
  (.live ⟨28805, by decide⟩, .live ⟨28806, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨28807, by decide⟩),
  (.live ⟨28808, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨28809, by decide⟩, .live ⟨28810, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,false], .live ⟨28811, by decide⟩),
  (.live ⟨28812, by decide⟩, .live ⟨28813, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨28814, by decide⟩),
  (.live ⟨28815, by decide⟩, .live ⟨28816, by decide⟩),
  (.live ⟨28817, by decide⟩, .live ⟨28818, by decide⟩),
  (.live ⟨28819, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨28820, by decide⟩, .live ⟨28821, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨28822, by decide⟩),
  (.live ⟨28823, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨28824, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨28825, by decide⟩, .live ⟨28826, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨28827, by decide⟩),
  (.live ⟨28828, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨28829, by decide⟩),
  (.live ⟨28830, by decide⟩, .live ⟨28831, by decide⟩),
  (.live ⟨28832, by decide⟩, .live ⟨28833, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨28834, by decide⟩, .live ⟨28835, by decide⟩),
  (.live ⟨28836, by decide⟩, .live ⟨28837, by decide⟩),
  (.live ⟨28838, by decide⟩, .live ⟨28839, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.live ⟨28840, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨28841, by decide⟩, .live ⟨28842, by decide⟩),
  (.live ⟨28843, by decide⟩, .live ⟨28844, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨28845, by decide⟩),
  (.live ⟨28846, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨28847, by decide⟩, .live ⟨28848, by decide⟩),
  (.live ⟨28849, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨28850, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨28851, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨28852, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨28853, by decide⟩),
  (.live ⟨28854, by decide⟩, .live ⟨28855, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨28856, by decide⟩),
  (.live ⟨28857, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨28858, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨28859, by decide⟩, .live ⟨28860, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨28861, by decide⟩),
  (.live ⟨28862, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨28863, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨28864, by decide⟩),
  (.live ⟨28865, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨28866, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨28867, by decide⟩, .live ⟨28868, by decide⟩),
  (.live ⟨28869, by decide⟩, .live ⟨28870, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨28871, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨28872, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨28873, by decide⟩, .live ⟨28874, by decide⟩),
  (.live ⟨28875, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨28876, by decide⟩),
  (.live ⟨28877, by decide⟩, .live ⟨28878, by decide⟩),
  (.live ⟨28879, by decide⟩, .live ⟨28880, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨28881, by decide⟩),
  (.live ⟨28882, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨28883, by decide⟩, .live ⟨28884, by decide⟩),
  (.live ⟨28885, by decide⟩, .live ⟨28886, by decide⟩),
  (.live ⟨28887, by decide⟩, .live ⟨28888, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨28889, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨28890, by decide⟩, .live ⟨28891, by decide⟩),
  (.live ⟨28892, by decide⟩, .live ⟨28893, by decide⟩),
  (.live ⟨28894, by decide⟩, .live ⟨28895, by decide⟩),
  (.live ⟨28896, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 21259) (.missing, .missing)
def part0 : List ℕ := [21259, 21260, 21261, 21262, 21263, 21264, 21265, 21266, 21267, 21268, 21269, 21270, 21271, 21272, 21273, 21274]
def part1 : List ℕ := [21275, 21276, 21277, 21278, 21279, 21280, 21281, 21282, 21283, 21284, 21285, 21286, 21287, 21288, 21289, 21290]
def part2 : List ℕ := [21291, 21292, 21293, 21294, 21295, 21296, 21297, 21298, 21299, 21300, 21301, 21302, 21303, 21304, 21305, 21306]
def part3 : List ℕ := [21307, 21308, 21309, 21310, 21311, 21312, 21313, 21314, 21315, 21316, 21317, 21318, 21319, 21320, 21321, 21322]
def part4 : List ℕ := [21323, 21324, 21325, 21326, 21327, 21328, 21329, 21330, 21331, 21332, 21333, 21334, 21335, 21336, 21337, 21338]
def part5 : List ℕ := [21339, 21340, 21341, 21342, 21343, 21344, 21345, 21346, 21347, 21348, 21349, 21350, 21351, 21352]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5)))))
theorem parts_exact : allParts = List.range' 21259 94 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 21259 94).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5)))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5)))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5)).mpr ⟨part4_checked, part5_checked⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 21259 21353 := isem_of_all desc 28897 21259 94 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_21259
