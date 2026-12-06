import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_02943`: parents 2943 … 3070

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 2943 3071` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_02943
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨4790, by decide⟩, .live ⟨4791, by decide⟩),
  (.live ⟨4792, by decide⟩, .live ⟨4793, by decide⟩),
  (.live ⟨4794, by decide⟩, .live ⟨4795, by decide⟩),
  (.live ⟨4796, by decide⟩, .live ⟨4797, by decide⟩),
  (.live ⟨4798, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨4799, by decide⟩, .live ⟨4800, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨4801, by decide⟩),
  (.live ⟨4802, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨4803, by decide⟩, .live ⟨4804, by decide⟩),
  (.live ⟨4805, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨4806, by decide⟩, .live ⟨4807, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨4808, by decide⟩),
  (.live ⟨4809, by decide⟩, .live ⟨4810, by decide⟩),
  (.live ⟨4811, by decide⟩, .live ⟨4812, by decide⟩),
  (.live ⟨4813, by decide⟩, .live ⟨4814, by decide⟩),
  (.live ⟨4815, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨4816, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨4817, by decide⟩, .live ⟨4818, by decide⟩),
  (.live ⟨4819, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨4820, by decide⟩),
  (.live ⟨4821, by decide⟩, .live ⟨4822, by decide⟩),
  (.live ⟨4823, by decide⟩, .live ⟨4824, by decide⟩),
  (.live ⟨4825, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨4826, by decide⟩),
  (.live ⟨4827, by decide⟩, .live ⟨4828, by decide⟩),
  (.live ⟨4829, by decide⟩, .live ⟨4830, by decide⟩),
  (.live ⟨4831, by decide⟩, .live ⟨4832, by decide⟩),
  (.live ⟨4833, by decide⟩, .live ⟨4834, by decide⟩),
  (.live ⟨4835, by decide⟩, .live ⟨4836, by decide⟩),
  (.live ⟨4837, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨4838, by decide⟩, .live ⟨4839, by decide⟩),
  (.live ⟨4840, by decide⟩, .live ⟨4841, by decide⟩),
  (.live ⟨4842, by decide⟩, .live ⟨4843, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨4844, by decide⟩),
  (.live ⟨4845, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨4846, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.live ⟨4847, by decide⟩, .live ⟨4848, by decide⟩),
  (.live ⟨4849, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨4850, by decide⟩, .live ⟨4851, by decide⟩),
  (.live ⟨4852, by decide⟩, .live ⟨4853, by decide⟩),
  (.live ⟨4854, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨4855, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨4856, by decide⟩, .live ⟨4857, by decide⟩),
  (.live ⟨4858, by decide⟩, .live ⟨4859, by decide⟩),
  (.live ⟨4860, by decide⟩, .live ⟨4861, by decide⟩),
  (.live ⟨4862, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨4863, by decide⟩, .live ⟨4864, by decide⟩),
  (.live ⟨4865, by decide⟩, .live ⟨4866, by decide⟩),
  (.live ⟨4867, by decide⟩, .live ⟨4868, by decide⟩),
  (.live ⟨4869, by decide⟩, .live ⟨4870, by decide⟩),
  (.live ⟨4871, by decide⟩, .live ⟨4872, by decide⟩),
  (.live ⟨4873, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨4874, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨4875, by decide⟩, .live ⟨4876, by decide⟩),
  (.live ⟨4877, by decide⟩, .live ⟨4878, by decide⟩),
  (.live ⟨4879, by decide⟩, .live ⟨4880, by decide⟩),
  (.live ⟨4881, by decide⟩, .live ⟨4882, by decide⟩),
  (.live ⟨4883, by decide⟩, .live ⟨4884, by decide⟩),
  (.live ⟨4885, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨4886, by decide⟩, .live ⟨4887, by decide⟩),
  (.live ⟨4888, by decide⟩, .live ⟨4889, by decide⟩),
  (.live ⟨4890, by decide⟩, .live ⟨4891, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨4892, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨4893, by decide⟩),
  (.live ⟨4894, by decide⟩, .live ⟨4895, by decide⟩),
  (.live ⟨4896, by decide⟩, .live ⟨4897, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨4898, by decide⟩),
  (.live ⟨4899, by decide⟩, .live ⟨4900, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨4901, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,false], .live ⟨4902, by decide⟩),
  (.live ⟨4903, by decide⟩, .live ⟨4904, by decide⟩),
  (.live ⟨4905, by decide⟩, .live ⟨4906, by decide⟩),
  (.live ⟨4907, by decide⟩, .live ⟨4908, by decide⟩),
  (.live ⟨4909, by decide⟩, .live ⟨4910, by decide⟩),
  (.live ⟨4911, by decide⟩, .live ⟨4912, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,false], .live ⟨4913, by decide⟩),
  (.live ⟨4914, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨4915, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,false], .live ⟨4916, by decide⟩),
  (.live ⟨4917, by decide⟩, .live ⟨4918, by decide⟩),
  (.live ⟨4919, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨4920, by decide⟩, .live ⟨4921, by decide⟩),
  (.live ⟨4922, by decide⟩, .live ⟨4923, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨4924, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨4925, by decide⟩),
  (.live ⟨4926, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨4927, by decide⟩, .live ⟨4928, by decide⟩),
  (.live ⟨4929, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨4930, by decide⟩, .live ⟨4931, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,false], .live ⟨4932, by decide⟩),
  (.live ⟨4933, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨4934, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,false], .live ⟨4935, by decide⟩),
  (.live ⟨4936, by decide⟩, .live ⟨4937, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨4938, by decide⟩),
  (.live ⟨4939, by decide⟩, .live ⟨4940, by decide⟩),
  (.live ⟨4941, by decide⟩, .live ⟨4942, by decide⟩),
  (.live ⟨4943, by decide⟩, .live ⟨4944, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,false], .live ⟨4945, by decide⟩),
  (.live ⟨4946, by decide⟩, .live ⟨4947, by decide⟩),
  (.live ⟨4948, by decide⟩, .live ⟨4949, by decide⟩),
  (.live ⟨4950, by decide⟩, .live ⟨4951, by decide⟩),
  (.live ⟨4952, by decide⟩, .live ⟨4953, by decide⟩),
  (.live ⟨4954, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨4955, by decide⟩),
  (.live ⟨4956, by decide⟩, .live ⟨4957, by decide⟩),
  (.live ⟨4958, by decide⟩, .live ⟨4959, by decide⟩),
  (.live ⟨4960, by decide⟩, .live ⟨4961, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨4962, by decide⟩),
  (.live ⟨4963, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨4964, by decide⟩, .live ⟨4965, by decide⟩),
  (.live ⟨4966, by decide⟩, .live ⟨4967, by decide⟩),
  (.live ⟨4968, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨4969, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨4970, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨4971, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨4972, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨4973, by decide⟩),
  (.live ⟨4974, by decide⟩, .live ⟨4975, by decide⟩),
  (.live ⟨4976, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨4977, by decide⟩),
  (.live ⟨4978, by decide⟩, .live ⟨4979, by decide⟩),
  (.live ⟨4980, by decide⟩, .live ⟨4981, by decide⟩),
  (.live ⟨4982, by decide⟩, .live ⟨4983, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨4984, by decide⟩),
  (.live ⟨4985, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨4986, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 2943 < data.size then data[k - 2943]'h else (.missing, .missing)
def part0 : List ℕ := [2943, 2944, 2945, 2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953, 2954, 2955, 2956, 2957, 2958]
def part1 : List ℕ := [2959, 2960, 2961, 2962, 2963, 2964, 2965, 2966, 2967, 2968, 2969, 2970, 2971, 2972, 2973, 2974]
def part2 : List ℕ := [2975, 2976, 2977, 2978, 2979, 2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987, 2988, 2989, 2990]
def part3 : List ℕ := [2991, 2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001, 3002, 3003, 3004, 3005, 3006]
def part4 : List ℕ := [3007, 3008, 3009, 3010, 3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3022]
def part5 : List ℕ := [3023, 3024, 3025, 3026, 3027, 3028, 3029, 3030, 3031, 3032, 3033, 3034, 3035, 3036, 3037, 3038]
def part6 : List ℕ := [3039, 3040, 3041, 3042, 3043, 3044, 3045, 3046, 3047, 3048, 3049, 3050, 3051, 3052, 3053, 3054]
def part7 : List ℕ := [3055, 3056, 3057, 3058, 3059, 3060, 3061, 3062, 3063, 3064, 3065, 3066, 3067, 3068, 3069, 3070]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 2943 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 2943 128).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 2943 3071 := isem_of_all desc 6703 2943 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_02943
