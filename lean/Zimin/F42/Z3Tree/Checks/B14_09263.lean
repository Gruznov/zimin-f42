import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_09263`: parents 9263 … 9390

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 9263 9391` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_09263
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨13743, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨13744, by decide⟩, .live ⟨13745, by decide⟩),
  (.live ⟨13746, by decide⟩, .live ⟨13747, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨13748, by decide⟩),
  (.live ⟨13749, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨13750, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨13751, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨13752, by decide⟩, .live ⟨13753, by decide⟩),
  (.live ⟨13754, by decide⟩, .live ⟨13755, by decide⟩),
  (.live ⟨13756, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,false,true]),
  (.live ⟨13757, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨13758, by decide⟩, .live ⟨13759, by decide⟩),
  (.live ⟨13760, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.live ⟨13761, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨13762, by decide⟩),
  (.live ⟨13763, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.live ⟨13764, by decide⟩, .live ⟨13765, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨13766, by decide⟩),
  (.live ⟨13767, by decide⟩, .live ⟨13768, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨13769, by decide⟩),
  (.live ⟨13770, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.live ⟨13771, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨13772, by decide⟩, .live ⟨13773, by decide⟩),
  (.live ⟨13774, by decide⟩, .live ⟨13775, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13776, by decide⟩),
  (.live ⟨13777, by decide⟩, .live ⟨13778, by decide⟩),
  (.live ⟨13779, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.live ⟨13780, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨13781, by decide⟩),
  (.live ⟨13782, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨13783, by decide⟩, .live ⟨13784, by decide⟩),
  (.live ⟨13785, by decide⟩, .live ⟨13786, by decide⟩),
  (.live ⟨13787, by decide⟩, .live ⟨13788, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨13789, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨13790, by decide⟩),
  (.live ⟨13791, by decide⟩, .live ⟨13792, by decide⟩),
  (.live ⟨13793, by decide⟩, .live ⟨13794, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨13795, by decide⟩),
  (.live ⟨13796, by decide⟩, .live ⟨13797, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨13798, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨13799, by decide⟩),
  (.live ⟨13800, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨13801, by decide⟩, .live ⟨13802, by decide⟩),
  (.live ⟨13803, by decide⟩, .live ⟨13804, by decide⟩),
  (.live ⟨13805, by decide⟩, .live ⟨13806, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨13807, by decide⟩),
  (.live ⟨13808, by decide⟩, .live ⟨13809, by decide⟩),
  (.live ⟨13810, by decide⟩, .live ⟨13811, by decide⟩),
  (.live ⟨13812, by decide⟩, .live ⟨13813, by decide⟩),
  (.live ⟨13814, by decide⟩, .live ⟨13815, by decide⟩),
  (.live ⟨13816, by decide⟩, .live ⟨13817, by decide⟩),
  (.live ⟨13818, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨13819, by decide⟩),
  (.live ⟨13820, by decide⟩, .live ⟨13821, by decide⟩),
  (.live ⟨13822, by decide⟩, .live ⟨13823, by decide⟩),
  (.live ⟨13824, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨13825, by decide⟩),
  (.live ⟨13826, by decide⟩, .live ⟨13827, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨13828, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨13829, by decide⟩),
  (.live ⟨13830, by decide⟩, .live ⟨13831, by decide⟩),
  (.live ⟨13832, by decide⟩, .live ⟨13833, by decide⟩),
  (.live ⟨13834, by decide⟩, .live ⟨13835, by decide⟩),
  (.live ⟨13836, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨13837, by decide⟩, .live ⟨13838, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨13839, by decide⟩),
  (.live ⟨13840, by decide⟩, .live ⟨13841, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨13842, by decide⟩),
  (.live ⟨13843, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨13844, by decide⟩, .live ⟨13845, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨13846, by decide⟩),
  (.live ⟨13847, by decide⟩, .live ⟨13848, by decide⟩),
  (.live ⟨13849, by decide⟩, .live ⟨13850, by decide⟩),
  (.live ⟨13851, by decide⟩, .live ⟨13852, by decide⟩),
  (.live ⟨13853, by decide⟩, .live ⟨13854, by decide⟩),
  (.live ⟨13855, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨13856, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨13857, by decide⟩),
  (.live ⟨13858, by decide⟩, .live ⟨13859, by decide⟩),
  (.live ⟨13860, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨13861, by decide⟩, .live ⟨13862, by decide⟩),
  (.live ⟨13863, by decide⟩, .live ⟨13864, by decide⟩),
  (.live ⟨13865, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨13866, by decide⟩),
  (.live ⟨13867, by decide⟩, .live ⟨13868, by decide⟩),
  (.live ⟨13869, by decide⟩, .live ⟨13870, by decide⟩),
  (.live ⟨13871, by decide⟩, .live ⟨13872, by decide⟩),
  (.live ⟨13873, by decide⟩, .live ⟨13874, by decide⟩),
  (.live ⟨13875, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨13876, by decide⟩),
  (.live ⟨13877, by decide⟩, .live ⟨13878, by decide⟩),
  (.live ⟨13879, by decide⟩, .live ⟨13880, by decide⟩),
  (.live ⟨13881, by decide⟩, .live ⟨13882, by decide⟩),
  (.live ⟨13883, by decide⟩, .live ⟨13884, by decide⟩),
  (.live ⟨13885, by decide⟩, .live ⟨13886, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨13887, by decide⟩),
  (.live ⟨13888, by decide⟩, .live ⟨13889, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨13890, by decide⟩),
  (.live ⟨13891, by decide⟩, .live ⟨13892, by decide⟩),
  (.live ⟨13893, by decide⟩, .live ⟨13894, by decide⟩),
  (.live ⟨13895, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨13896, by decide⟩, .live ⟨13897, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨13898, by decide⟩),
  (.live ⟨13899, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨13900, by decide⟩, .live ⟨13901, by decide⟩),
  (.live ⟨13902, by decide⟩, .live ⟨13903, by decide⟩),
  (.live ⟨13904, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨13905, by decide⟩, .live ⟨13906, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨13907, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨13908, by decide⟩),
  (.live ⟨13909, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨13910, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨13911, by decide⟩, .live ⟨13912, by decide⟩),
  (.live ⟨13913, by decide⟩, .live ⟨13914, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨13915, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨13916, by decide⟩),
  (.live ⟨13917, by decide⟩, .live ⟨13918, by decide⟩),
  (.live ⟨13919, by decide⟩, .live ⟨13920, by decide⟩),
  (.live ⟨13921, by decide⟩, .live ⟨13922, by decide⟩),
  (.live ⟨13923, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨13924, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨13925, by decide⟩),
  (.live ⟨13926, by decide⟩, .live ⟨13927, by decide⟩),
  (.live ⟨13928, by decide⟩, .live ⟨13929, by decide⟩),
  (.live ⟨13930, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨13931, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨13932, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 9263 < data.size then data[k - 9263]'h else (.missing, .missing)
def part0 : List ℕ := [9263, 9264, 9265, 9266, 9267, 9268, 9269, 9270, 9271, 9272, 9273, 9274, 9275, 9276, 9277, 9278]
def part1 : List ℕ := [9279, 9280, 9281, 9282, 9283, 9284, 9285, 9286, 9287, 9288, 9289, 9290, 9291, 9292, 9293, 9294]
def part2 : List ℕ := [9295, 9296, 9297, 9298, 9299, 9300, 9301, 9302, 9303, 9304, 9305, 9306, 9307, 9308, 9309, 9310]
def part3 : List ℕ := [9311, 9312, 9313, 9314, 9315, 9316, 9317, 9318, 9319, 9320, 9321, 9322, 9323, 9324, 9325, 9326]
def part4 : List ℕ := [9327, 9328, 9329, 9330, 9331, 9332, 9333, 9334, 9335, 9336, 9337, 9338, 9339, 9340, 9341, 9342]
def part5 : List ℕ := [9343, 9344, 9345, 9346, 9347, 9348, 9349, 9350, 9351, 9352, 9353, 9354, 9355, 9356, 9357, 9358]
def part6 : List ℕ := [9359, 9360, 9361, 9362, 9363, 9364, 9365, 9366, 9367, 9368, 9369, 9370, 9371, 9372, 9373, 9374]
def part7 : List ℕ := [9375, 9376, 9377, 9378, 9379, 9380, 9381, 9382, 9383, 9384, 9385, 9386, 9387, 9388, 9389, 9390]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 9263 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 9263 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 9263 9391 := isem_of_all desc 15115 9263 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_09263
