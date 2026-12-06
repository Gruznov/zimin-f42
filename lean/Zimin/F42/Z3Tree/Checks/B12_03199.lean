import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_03199`: parents 3199 … 3326

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 3199 3327` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_03199
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨5172, by decide⟩),
  (.live ⟨5173, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨5174, by decide⟩, .live ⟨5175, by decide⟩),
  (.live ⟨5176, by decide⟩, .live ⟨5177, by decide⟩),
  (.live ⟨5178, by decide⟩, .live ⟨5179, by decide⟩),
  (.live ⟨5180, by decide⟩, .cut ⟨[true], [false,false], [true,true,false]⟩ [true,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨5181, by decide⟩, .live ⟨5182, by decide⟩),
  (.live ⟨5183, by decide⟩, .live ⟨5184, by decide⟩),
  (.live ⟨5185, by decide⟩, .live ⟨5186, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨5187, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨5188, by decide⟩, .live ⟨5189, by decide⟩),
  (.live ⟨5190, by decide⟩, .live ⟨5191, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨5192, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .live ⟨5193, by decide⟩),
  (.live ⟨5194, by decide⟩, .live ⟨5195, by decide⟩),
  (.live ⟨5196, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨5197, by decide⟩, .live ⟨5198, by decide⟩),
  (.live ⟨5199, by decide⟩, .live ⟨5200, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨5201, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .live ⟨5202, by decide⟩),
  (.live ⟨5203, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨5204, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨5205, by decide⟩, .live ⟨5206, by decide⟩),
  (.live ⟨5207, by decide⟩, .live ⟨5208, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨5209, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,false], .live ⟨5210, by decide⟩),
  (.live ⟨5211, by decide⟩, .live ⟨5212, by decide⟩),
  (.live ⟨5213, by decide⟩, .live ⟨5214, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨5215, by decide⟩),
  (.live ⟨5216, by decide⟩, .live ⟨5217, by decide⟩),
  (.live ⟨5218, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨5219, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨5220, by decide⟩),
  (.live ⟨5221, by decide⟩, .live ⟨5222, by decide⟩),
  (.live ⟨5223, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨5224, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨5225, by decide⟩),
  (.live ⟨5226, by decide⟩, .live ⟨5227, by decide⟩),
  (.live ⟨5228, by decide⟩, .live ⟨5229, by decide⟩),
  (.live ⟨5230, by decide⟩, .live ⟨5231, by decide⟩),
  (.live ⟨5232, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨5233, by decide⟩, .live ⟨5234, by decide⟩),
  (.live ⟨5235, by decide⟩, .live ⟨5236, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨5237, by decide⟩),
  (.live ⟨5238, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨5239, by decide⟩),
  (.live ⟨5240, by decide⟩, .live ⟨5241, by decide⟩),
  (.live ⟨5242, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨5243, by decide⟩, .live ⟨5244, by decide⟩),
  (.live ⟨5245, by decide⟩, .live ⟨5246, by decide⟩),
  (.live ⟨5247, by decide⟩, .live ⟨5248, by decide⟩),
  (.live ⟨5249, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨5250, by decide⟩, .live ⟨5251, by decide⟩),
  (.live ⟨5252, by decide⟩, .live ⟨5253, by decide⟩),
  (.live ⟨5254, by decide⟩, .live ⟨5255, by decide⟩),
  (.live ⟨5256, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨5257, by decide⟩, .live ⟨5258, by decide⟩),
  (.live ⟨5259, by decide⟩, .live ⟨5260, by decide⟩),
  (.live ⟨5261, by decide⟩, .live ⟨5262, by decide⟩),
  (.live ⟨5263, by decide⟩, .live ⟨5264, by decide⟩),
  (.live ⟨5265, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨5266, by decide⟩),
  (.live ⟨5267, by decide⟩, .live ⟨5268, by decide⟩),
  (.live ⟨5269, by decide⟩, .live ⟨5270, by decide⟩),
  (.live ⟨5271, by decide⟩, .live ⟨5272, by decide⟩),
  (.live ⟨5273, by decide⟩, .live ⟨5274, by decide⟩),
  (.live ⟨5275, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨5276, by decide⟩),
  (.live ⟨5277, by decide⟩, .live ⟨5278, by decide⟩),
  (.live ⟨5279, by decide⟩, .live ⟨5280, by decide⟩),
  (.live ⟨5281, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨5282, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨5283, by decide⟩),
  (.live ⟨5284, by decide⟩, .live ⟨5285, by decide⟩),
  (.live ⟨5286, by decide⟩, .live ⟨5287, by decide⟩),
  (.live ⟨5288, by decide⟩, .live ⟨5289, by decide⟩),
  (.live ⟨5290, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨5291, by decide⟩, .live ⟨5292, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨5293, by decide⟩),
  (.live ⟨5294, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨5295, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨5296, by decide⟩),
  (.live ⟨5297, by decide⟩, .live ⟨5298, by decide⟩),
  (.live ⟨5299, by decide⟩, .live ⟨5300, by decide⟩),
  (.live ⟨5301, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨5302, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨5303, by decide⟩),
  (.live ⟨5304, by decide⟩, .live ⟨5305, by decide⟩),
  (.live ⟨5306, by decide⟩, .live ⟨5307, by decide⟩),
  (.live ⟨5308, by decide⟩, .live ⟨5309, by decide⟩),
  (.live ⟨5310, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨5311, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨5312, by decide⟩, .live ⟨5313, by decide⟩),
  (.live ⟨5314, by decide⟩, .live ⟨5315, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨5316, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨5317, by decide⟩),
  (.live ⟨5318, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨5319, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨5320, by decide⟩, .live ⟨5321, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨5322, by decide⟩),
  (.live ⟨5323, by decide⟩, .live ⟨5324, by decide⟩),
  (.live ⟨5325, by decide⟩, .live ⟨5326, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨5327, by decide⟩),
  (.live ⟨5328, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨5329, by decide⟩, .live ⟨5330, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨5331, by decide⟩),
  (.live ⟨5332, by decide⟩, .live ⟨5333, by decide⟩),
  (.live ⟨5334, by decide⟩, .live ⟨5335, by decide⟩),
  (.live ⟨5336, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨5337, by decide⟩, .live ⟨5338, by decide⟩),
  (.live ⟨5339, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨5340, by decide⟩, .live ⟨5341, by decide⟩),
  (.live ⟨5342, by decide⟩, .live ⟨5343, by decide⟩),
  (.live ⟨5344, by decide⟩, .live ⟨5345, by decide⟩),
  (.live ⟨5346, by decide⟩, .live ⟨5347, by decide⟩),
  (.live ⟨5348, by decide⟩, .live ⟨5349, by decide⟩),
  (.live ⟨5350, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨5351, by decide⟩),
  (.live ⟨5352, by decide⟩, .live ⟨5353, by decide⟩),
  (.live ⟨5354, by decide⟩, .live ⟨5355, by decide⟩),
  (.live ⟨5356, by decide⟩, .live ⟨5357, by decide⟩),
  (.live ⟨5358, by decide⟩, .live ⟨5359, by decide⟩),
  (.live ⟨5360, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨5361, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 3199 < data.size then data[k - 3199]'h else (.missing, .missing)
def part0 : List ℕ := [3199, 3200, 3201, 3202, 3203, 3204, 3205, 3206, 3207, 3208, 3209, 3210, 3211, 3212, 3213, 3214]
def part1 : List ℕ := [3215, 3216, 3217, 3218, 3219, 3220, 3221, 3222, 3223, 3224, 3225, 3226, 3227, 3228, 3229, 3230]
def part2 : List ℕ := [3231, 3232, 3233, 3234, 3235, 3236, 3237, 3238, 3239, 3240, 3241, 3242, 3243, 3244, 3245, 3246]
def part3 : List ℕ := [3247, 3248, 3249, 3250, 3251, 3252, 3253, 3254, 3255, 3256, 3257, 3258, 3259, 3260, 3261, 3262]
def part4 : List ℕ := [3263, 3264, 3265, 3266, 3267, 3268, 3269, 3270, 3271, 3272, 3273, 3274, 3275, 3276, 3277, 3278]
def part5 : List ℕ := [3279, 3280, 3281, 3282, 3283, 3284, 3285, 3286, 3287, 3288, 3289, 3290, 3291, 3292, 3293, 3294]
def part6 : List ℕ := [3295, 3296, 3297, 3298, 3299, 3300, 3301, 3302, 3303, 3304, 3305, 3306, 3307, 3308, 3309, 3310]
def part7 : List ℕ := [3311, 3312, 3313, 3314, 3315, 3316, 3317, 3318, 3319, 3320, 3321, 3322, 3323, 3324, 3325, 3326]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 3199 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 3199 128).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 3199 3327 := isem_of_all desc 6703 3199 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_03199
