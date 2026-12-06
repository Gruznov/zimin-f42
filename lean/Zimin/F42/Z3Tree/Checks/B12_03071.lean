import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_03071`: parents 3071 … 3198

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 3071 3199` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_03071
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨4987, by decide⟩, .live ⟨4988, by decide⟩),
  (.live ⟨4989, by decide⟩, .live ⟨4990, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨4991, by decide⟩),
  (.live ⟨4992, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨4993, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,false], .live ⟨4994, by decide⟩),
  (.live ⟨4995, by decide⟩, .live ⟨4996, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨4997, by decide⟩),
  (.live ⟨4998, by decide⟩, .live ⟨4999, by decide⟩),
  (.live ⟨5000, by decide⟩, .live ⟨5001, by decide⟩),
  (.live ⟨5002, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨5003, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨5004, by decide⟩),
  (.live ⟨5005, by decide⟩, .live ⟨5006, by decide⟩),
  (.live ⟨5007, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨5008, by decide⟩, .live ⟨5009, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨5010, by decide⟩),
  (.live ⟨5011, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨5012, by decide⟩, .live ⟨5013, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨5014, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨5015, by decide⟩),
  (.live ⟨5016, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨5017, by decide⟩, .live ⟨5018, by decide⟩),
  (.live ⟨5019, by decide⟩, .live ⟨5020, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨5021, by decide⟩),
  (.live ⟨5022, by decide⟩, .live ⟨5023, by decide⟩),
  (.live ⟨5024, by decide⟩, .live ⟨5025, by decide⟩),
  (.live ⟨5026, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨5027, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨5028, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨5029, by decide⟩, .live ⟨5030, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨5031, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨5032, by decide⟩),
  (.live ⟨5033, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨5034, by decide⟩, .live ⟨5035, by decide⟩),
  (.live ⟨5036, by decide⟩, .live ⟨5037, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨5038, by decide⟩),
  (.live ⟨5039, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨5040, by decide⟩, .live ⟨5041, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨5042, by decide⟩),
  (.live ⟨5043, by decide⟩, .live ⟨5044, by decide⟩),
  (.live ⟨5045, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨5046, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨5047, by decide⟩),
  (.live ⟨5048, by decide⟩, .live ⟨5049, by decide⟩),
  (.live ⟨5050, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨5051, by decide⟩, .live ⟨5052, by decide⟩),
  (.live ⟨5053, by decide⟩, .live ⟨5054, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨5055, by decide⟩),
  (.live ⟨5056, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨5057, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨5058, by decide⟩, .live ⟨5059, by decide⟩),
  (.live ⟨5060, by decide⟩, .live ⟨5061, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨5062, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨5063, by decide⟩),
  (.live ⟨5064, by decide⟩, .live ⟨5065, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,true,false], .live ⟨5066, by decide⟩),
  (.live ⟨5067, by decide⟩, .live ⟨5068, by decide⟩),
  (.live ⟨5069, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨5070, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨5071, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨5072, by decide⟩),
  (.live ⟨5073, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨5074, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨5075, by decide⟩, .live ⟨5076, by decide⟩),
  (.live ⟨5077, by decide⟩, .live ⟨5078, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨5079, by decide⟩),
  (.live ⟨5080, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨5081, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨5082, by decide⟩, .live ⟨5083, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨5084, by decide⟩),
  (.live ⟨5085, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨5086, by decide⟩, .live ⟨5087, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨5088, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨5089, by decide⟩),
  (.live ⟨5090, by decide⟩, .live ⟨5091, by decide⟩),
  (.live ⟨5092, by decide⟩, .live ⟨5093, by decide⟩),
  (.live ⟨5094, by decide⟩, .live ⟨5095, by decide⟩),
  (.live ⟨5096, by decide⟩, .live ⟨5097, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,true,false], .live ⟨5098, by decide⟩),
  (.live ⟨5099, by decide⟩, .live ⟨5100, by decide⟩),
  (.live ⟨5101, by decide⟩, .live ⟨5102, by decide⟩),
  (.live ⟨5103, by decide⟩, .live ⟨5104, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,true,false], .live ⟨5105, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨5106, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨5107, by decide⟩),
  (.live ⟨5108, by decide⟩, .live ⟨5109, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨5110, by decide⟩),
  (.live ⟨5111, by decide⟩, .live ⟨5112, by decide⟩),
  (.live ⟨5113, by decide⟩, .live ⟨5114, by decide⟩),
  (.live ⟨5115, by decide⟩, .live ⟨5116, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨5117, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨5118, by decide⟩),
  (.live ⟨5119, by decide⟩, .live ⟨5120, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨5121, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true]⟩ [false,true,true,false,false,false,true,false,true,false,true,true,false], .live ⟨5122, by decide⟩),
  (.live ⟨5123, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨5124, by decide⟩, .live ⟨5125, by decide⟩),
  (.live ⟨5126, by decide⟩, .live ⟨5127, by decide⟩),
  (.live ⟨5128, by decide⟩, .live ⟨5129, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨5130, by decide⟩),
  (.live ⟨5131, by decide⟩, .live ⟨5132, by decide⟩),
  (.live ⟨5133, by decide⟩, .live ⟨5134, by decide⟩),
  (.live ⟨5135, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨5136, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨5137, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .live ⟨5138, by decide⟩),
  (.live ⟨5139, by decide⟩, .live ⟨5140, by decide⟩),
  (.live ⟨5141, by decide⟩, .live ⟨5142, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,false], .live ⟨5143, by decide⟩),
  (.live ⟨5144, by decide⟩, .live ⟨5145, by decide⟩),
  (.live ⟨5146, by decide⟩, .live ⟨5147, by decide⟩),
  (.live ⟨5148, by decide⟩, .live ⟨5149, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨5150, by decide⟩),
  (.live ⟨5151, by decide⟩, .live ⟨5152, by decide⟩),
  (.live ⟨5153, by decide⟩, .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨5154, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨5155, by decide⟩, .live ⟨5156, by decide⟩),
  (.live ⟨5157, by decide⟩, .live ⟨5158, by decide⟩),
  (.live ⟨5159, by decide⟩, .live ⟨5160, by decide⟩),
  (.live ⟨5161, by decide⟩, .live ⟨5162, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨5163, by decide⟩),
  (.live ⟨5164, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨5165, by decide⟩, .live ⟨5166, by decide⟩),
  (.live ⟨5167, by decide⟩, .live ⟨5168, by decide⟩),
  (.live ⟨5169, by decide⟩, .live ⟨5170, by decide⟩),
  (.live ⟨5171, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 3071 < data.size then data[k - 3071]'h else (.missing, .missing)
def part0 : List ℕ := [3071, 3072, 3073, 3074, 3075, 3076, 3077, 3078, 3079, 3080, 3081, 3082, 3083, 3084, 3085, 3086]
def part1 : List ℕ := [3087, 3088, 3089, 3090, 3091, 3092, 3093, 3094, 3095, 3096, 3097, 3098, 3099, 3100, 3101, 3102]
def part2 : List ℕ := [3103, 3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111, 3112, 3113, 3114, 3115, 3116, 3117, 3118]
def part3 : List ℕ := [3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134]
def part4 : List ℕ := [3135, 3136, 3137, 3138, 3139, 3140, 3141, 3142, 3143, 3144, 3145, 3146, 3147, 3148, 3149, 3150]
def part5 : List ℕ := [3151, 3152, 3153, 3154, 3155, 3156, 3157, 3158, 3159, 3160, 3161, 3162, 3163, 3164, 3165, 3166]
def part6 : List ℕ := [3167, 3168, 3169, 3170, 3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178, 3179, 3180, 3181, 3182]
def part7 : List ℕ := [3183, 3184, 3185, 3186, 3187, 3188, 3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197, 3198]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 3071 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 3071 128).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 3071 3199 := isem_of_all desc 6703 3071 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_03071
