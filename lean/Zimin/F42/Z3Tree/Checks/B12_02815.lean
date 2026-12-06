import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_02815`: parents 2815 … 2942

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 2815 2943` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_02815
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨4595, by decide⟩, .live ⟨4596, by decide⟩),
  (.live ⟨4597, by decide⟩, .live ⟨4598, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨4599, by decide⟩),
  (.live ⟨4600, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨4601, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨4602, by decide⟩, .live ⟨4603, by decide⟩),
  (.live ⟨4604, by decide⟩, .live ⟨4605, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨4606, by decide⟩),
  (.live ⟨4607, by decide⟩, .live ⟨4608, by decide⟩),
  (.live ⟨4609, by decide⟩, .live ⟨4610, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨4611, by decide⟩),
  (.live ⟨4612, by decide⟩, .live ⟨4613, by decide⟩),
  (.live ⟨4614, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨4615, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨4616, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨4617, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨4618, by decide⟩),
  (.live ⟨4619, by decide⟩, .live ⟨4620, by decide⟩),
  (.live ⟨4621, by decide⟩, .live ⟨4622, by decide⟩),
  (.live ⟨4623, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨4624, by decide⟩, .live ⟨4625, by decide⟩),
  (.live ⟨4626, by decide⟩, .live ⟨4627, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false]⟩ [false,true,false,true,true,false,true,true,false,false,true,false], .live ⟨4628, by decide⟩),
  (.live ⟨4629, by decide⟩, .live ⟨4630, by decide⟩),
  (.live ⟨4631, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨4632, by decide⟩, .live ⟨4633, by decide⟩),
  (.live ⟨4634, by decide⟩, .live ⟨4635, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨4636, by decide⟩),
  (.live ⟨4637, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨4638, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨4639, by decide⟩, .live ⟨4640, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨4641, by decide⟩),
  (.live ⟨4642, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨4643, by decide⟩, .live ⟨4644, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨4645, by decide⟩),
  (.live ⟨4646, by decide⟩, .live ⟨4647, by decide⟩),
  (.live ⟨4648, by decide⟩, .live ⟨4649, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨4650, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨4651, by decide⟩),
  (.live ⟨4652, by decide⟩, .live ⟨4653, by decide⟩),
  (.live ⟨4654, by decide⟩, .live ⟨4655, by decide⟩),
  (.live ⟨4656, by decide⟩, .live ⟨4657, by decide⟩),
  (.live ⟨4658, by decide⟩, .live ⟨4659, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,true,false], .live ⟨4660, by decide⟩),
  (.live ⟨4661, by decide⟩, .live ⟨4662, by decide⟩),
  (.live ⟨4663, by decide⟩, .live ⟨4664, by decide⟩),
  (.live ⟨4665, by decide⟩, .live ⟨4666, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,true,false], .live ⟨4667, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨4668, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨4669, by decide⟩),
  (.live ⟨4670, by decide⟩, .live ⟨4671, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨4672, by decide⟩),
  (.live ⟨4673, by decide⟩, .live ⟨4674, by decide⟩),
  (.live ⟨4675, by decide⟩, .live ⟨4676, by decide⟩),
  (.live ⟨4677, by decide⟩, .live ⟨4678, by decide⟩),
  (.live ⟨4679, by decide⟩, .live ⟨4680, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨4681, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .live ⟨4682, by decide⟩),
  (.live ⟨4683, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨4684, by decide⟩),
  (.live ⟨4685, by decide⟩, .live ⟨4686, by decide⟩),
  (.live ⟨4687, by decide⟩, .live ⟨4688, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .live ⟨4689, by decide⟩),
  (.live ⟨4690, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨4691, by decide⟩, .live ⟨4692, by decide⟩),
  (.live ⟨4693, by decide⟩, .live ⟨4694, by decide⟩),
  (.live ⟨4695, by decide⟩, .live ⟨4696, by decide⟩),
  (.live ⟨4697, by decide⟩, .live ⟨4698, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨4699, by decide⟩),
  (.live ⟨4700, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨4701, by decide⟩, .live ⟨4702, by decide⟩),
  (.live ⟨4703, by decide⟩, .live ⟨4704, by decide⟩),
  (.live ⟨4705, by decide⟩, .live ⟨4706, by decide⟩),
  (.live ⟨4707, by decide⟩, .live ⟨4708, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨4709, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨4710, by decide⟩, .live ⟨4711, by decide⟩),
  (.live ⟨4712, by decide⟩, .live ⟨4713, by decide⟩),
  (.live ⟨4714, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨4715, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨4716, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .live ⟨4717, by decide⟩),
  (.live ⟨4718, by decide⟩, .live ⟨4719, by decide⟩),
  (.live ⟨4720, by decide⟩, .live ⟨4721, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨4722, by decide⟩),
  (.live ⟨4723, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨4724, by decide⟩, .live ⟨4725, by decide⟩),
  (.live ⟨4726, by decide⟩, .live ⟨4727, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨4728, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,false], .live ⟨4729, by decide⟩),
  (.live ⟨4730, by decide⟩, .live ⟨4731, by decide⟩),
  (.live ⟨4732, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨4733, by decide⟩, .live ⟨4734, by decide⟩),
  (.live ⟨4735, by decide⟩, .live ⟨4736, by decide⟩),
  (.live ⟨4737, by decide⟩, .live ⟨4738, by decide⟩),
  (.live ⟨4739, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨4740, by decide⟩),
  (.live ⟨4741, by decide⟩, .live ⟨4742, by decide⟩),
  (.live ⟨4743, by decide⟩, .live ⟨4744, by decide⟩),
  (.live ⟨4745, by decide⟩, .live ⟨4746, by decide⟩),
  (.live ⟨4747, by decide⟩, .live ⟨4748, by decide⟩),
  (.live ⟨4749, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨4750, by decide⟩, .live ⟨4751, by decide⟩),
  (.live ⟨4752, by decide⟩, .live ⟨4753, by decide⟩),
  (.live ⟨4754, by decide⟩, .live ⟨4755, by decide⟩),
  (.live ⟨4756, by decide⟩, .cut ⟨[true], [false], [true,true,false,false]⟩ [true,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨4757, by decide⟩, .live ⟨4758, by decide⟩),
  (.live ⟨4759, by decide⟩, .live ⟨4760, by decide⟩),
  (.live ⟨4761, by decide⟩, .live ⟨4762, by decide⟩),
  (.live ⟨4763, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨4764, by decide⟩, .live ⟨4765, by decide⟩),
  (.live ⟨4766, by decide⟩, .live ⟨4767, by decide⟩),
  (.live ⟨4768, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨4769, by decide⟩),
  (.live ⟨4770, by decide⟩, .live ⟨4771, by decide⟩),
  (.live ⟨4772, by decide⟩, .live ⟨4773, by decide⟩),
  (.live ⟨4774, by decide⟩, .live ⟨4775, by decide⟩),
  (.live ⟨4776, by decide⟩, .live ⟨4777, by decide⟩),
  (.live ⟨4778, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨4779, by decide⟩),
  (.live ⟨4780, by decide⟩, .live ⟨4781, by decide⟩),
  (.live ⟨4782, by decide⟩, .live ⟨4783, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨4784, by decide⟩),
  (.live ⟨4785, by decide⟩, .live ⟨4786, by decide⟩),
  (.live ⟨4787, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨4788, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨4789, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 2815 < data.size then data[k - 2815]'h else (.missing, .missing)
def part0 : List ℕ := [2815, 2816, 2817, 2818, 2819, 2820, 2821, 2822, 2823, 2824, 2825, 2826, 2827, 2828, 2829, 2830]
def part1 : List ℕ := [2831, 2832, 2833, 2834, 2835, 2836, 2837, 2838, 2839, 2840, 2841, 2842, 2843, 2844, 2845, 2846]
def part2 : List ℕ := [2847, 2848, 2849, 2850, 2851, 2852, 2853, 2854, 2855, 2856, 2857, 2858, 2859, 2860, 2861, 2862]
def part3 : List ℕ := [2863, 2864, 2865, 2866, 2867, 2868, 2869, 2870, 2871, 2872, 2873, 2874, 2875, 2876, 2877, 2878]
def part4 : List ℕ := [2879, 2880, 2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894]
def part5 : List ℕ := [2895, 2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905, 2906, 2907, 2908, 2909, 2910]
def part6 : List ℕ := [2911, 2912, 2913, 2914, 2915, 2916, 2917, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926]
def part7 : List ℕ := [2927, 2928, 2929, 2930, 2931, 2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 2815 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 2815 128).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 2815 2943 := isem_of_all desc 6703 2815 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_02815
