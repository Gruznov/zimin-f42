import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_03327`: parents 3327 … 3454

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 3327 3455` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_03327
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨5362, by decide⟩, .live ⟨5363, by decide⟩),
  (.live ⟨5364, by decide⟩, .live ⟨5365, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨5366, by decide⟩),
  (.live ⟨5367, by decide⟩, .live ⟨5368, by decide⟩),
  (.live ⟨5369, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨5370, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨5371, by decide⟩),
  (.live ⟨5372, by decide⟩, .live ⟨5373, by decide⟩),
  (.live ⟨5374, by decide⟩, .live ⟨5375, by decide⟩),
  (.live ⟨5376, by decide⟩, .live ⟨5377, by decide⟩),
  (.live ⟨5378, by decide⟩, .live ⟨5379, by decide⟩),
  (.live ⟨5380, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨5381, by decide⟩, .live ⟨5382, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨5383, by decide⟩),
  (.live ⟨5384, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨5385, by decide⟩, .live ⟨5386, by decide⟩),
  (.live ⟨5387, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨5388, by decide⟩, .live ⟨5389, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨5390, by decide⟩),
  (.live ⟨5391, by decide⟩, .live ⟨5392, by decide⟩),
  (.live ⟨5393, by decide⟩, .live ⟨5394, by decide⟩),
  (.live ⟨5395, by decide⟩, .live ⟨5396, by decide⟩),
  (.live ⟨5397, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨5398, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨5399, by decide⟩, .live ⟨5400, by decide⟩),
  (.live ⟨5401, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨5402, by decide⟩),
  (.live ⟨5403, by decide⟩, .live ⟨5404, by decide⟩),
  (.live ⟨5405, by decide⟩, .live ⟨5406, by decide⟩),
  (.live ⟨5407, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨5408, by decide⟩),
  (.live ⟨5409, by decide⟩, .live ⟨5410, by decide⟩),
  (.live ⟨5411, by decide⟩, .live ⟨5412, by decide⟩),
  (.live ⟨5413, by decide⟩, .live ⟨5414, by decide⟩),
  (.live ⟨5415, by decide⟩, .live ⟨5416, by decide⟩),
  (.live ⟨5417, by decide⟩, .live ⟨5418, by decide⟩),
  (.live ⟨5419, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨5420, by decide⟩, .live ⟨5421, by decide⟩),
  (.live ⟨5422, by decide⟩, .live ⟨5423, by decide⟩),
  (.live ⟨5424, by decide⟩, .live ⟨5425, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨5426, by decide⟩),
  (.live ⟨5427, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨5428, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.live ⟨5429, by decide⟩, .live ⟨5430, by decide⟩),
  (.live ⟨5431, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨5432, by decide⟩, .live ⟨5433, by decide⟩),
  (.live ⟨5434, by decide⟩, .live ⟨5435, by decide⟩),
  (.live ⟨5436, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨5437, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨5438, by decide⟩, .live ⟨5439, by decide⟩),
  (.live ⟨5440, by decide⟩, .live ⟨5441, by decide⟩),
  (.live ⟨5442, by decide⟩, .live ⟨5443, by decide⟩),
  (.live ⟨5444, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨5445, by decide⟩, .live ⟨5446, by decide⟩),
  (.live ⟨5447, by decide⟩, .live ⟨5448, by decide⟩),
  (.live ⟨5449, by decide⟩, .live ⟨5450, by decide⟩),
  (.live ⟨5451, by decide⟩, .live ⟨5452, by decide⟩),
  (.live ⟨5453, by decide⟩, .live ⟨5454, by decide⟩),
  (.live ⟨5455, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨5456, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨5457, by decide⟩, .live ⟨5458, by decide⟩),
  (.live ⟨5459, by decide⟩, .live ⟨5460, by decide⟩),
  (.live ⟨5461, by decide⟩, .live ⟨5462, by decide⟩),
  (.live ⟨5463, by decide⟩, .live ⟨5464, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨5465, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨5466, by decide⟩),
  (.live ⟨5467, by decide⟩, .live ⟨5468, by decide⟩),
  (.live ⟨5469, by decide⟩, .live ⟨5470, by decide⟩),
  (.live ⟨5471, by decide⟩, .live ⟨5472, by decide⟩),
  (.live ⟨5473, by decide⟩, .live ⟨5474, by decide⟩),
  (.live ⟨5475, by decide⟩, .live ⟨5476, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨5477, by decide⟩),
  (.live ⟨5478, by decide⟩, .live ⟨5479, by decide⟩),
  (.live ⟨5480, by decide⟩, .live ⟨5481, by decide⟩),
  (.live ⟨5482, by decide⟩, .live ⟨5483, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨5484, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨5485, by decide⟩),
  (.live ⟨5486, by decide⟩, .live ⟨5487, by decide⟩),
  (.live ⟨5488, by decide⟩, .live ⟨5489, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨5490, by decide⟩),
  (.live ⟨5491, by decide⟩, .live ⟨5492, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨5493, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨5494, by decide⟩),
  (.live ⟨5495, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨5496, by decide⟩, .live ⟨5497, by decide⟩),
  (.live ⟨5498, by decide⟩, .live ⟨5499, by decide⟩),
  (.live ⟨5500, by decide⟩, .live ⟨5501, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨5502, by decide⟩),
  (.live ⟨5503, by decide⟩, .live ⟨5504, by decide⟩),
  (.live ⟨5505, by decide⟩, .live ⟨5506, by decide⟩),
  (.live ⟨5507, by decide⟩, .live ⟨5508, by decide⟩),
  (.live ⟨5509, by decide⟩, .live ⟨5510, by decide⟩),
  (.live ⟨5511, by decide⟩, .live ⟨5512, by decide⟩),
  (.live ⟨5513, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨5514, by decide⟩),
  (.live ⟨5515, by decide⟩, .live ⟨5516, by decide⟩),
  (.live ⟨5517, by decide⟩, .live ⟨5518, by decide⟩),
  (.live ⟨5519, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨5520, by decide⟩),
  (.live ⟨5521, by decide⟩, .live ⟨5522, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨5523, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨5524, by decide⟩),
  (.live ⟨5525, by decide⟩, .live ⟨5526, by decide⟩),
  (.live ⟨5527, by decide⟩, .live ⟨5528, by decide⟩),
  (.live ⟨5529, by decide⟩, .live ⟨5530, by decide⟩),
  (.live ⟨5531, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨5532, by decide⟩, .live ⟨5533, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨5534, by decide⟩),
  (.live ⟨5535, by decide⟩, .live ⟨5536, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨5537, by decide⟩),
  (.live ⟨5538, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨5539, by decide⟩, .live ⟨5540, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨5541, by decide⟩),
  (.live ⟨5542, by decide⟩, .live ⟨5543, by decide⟩),
  (.live ⟨5544, by decide⟩, .live ⟨5545, by decide⟩),
  (.live ⟨5546, by decide⟩, .live ⟨5547, by decide⟩),
  (.live ⟨5548, by decide⟩, .live ⟨5549, by decide⟩),
  (.live ⟨5550, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨5551, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨5552, by decide⟩),
  (.live ⟨5553, by decide⟩, .live ⟨5554, by decide⟩),
  (.live ⟨5555, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨5556, by decide⟩, .live ⟨5557, by decide⟩),
  (.live ⟨5558, by decide⟩, .live ⟨5559, by decide⟩),
  (.live ⟨5560, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨5561, by decide⟩),
  (.live ⟨5562, by decide⟩, .live ⟨5563, by decide⟩),
  (.live ⟨5564, by decide⟩, .live ⟨5565, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 3327 < data.size then data[k - 3327]'h else (.missing, .missing)
def part0 : List ℕ := [3327, 3328, 3329, 3330, 3331, 3332, 3333, 3334, 3335, 3336, 3337, 3338, 3339, 3340, 3341, 3342]
def part1 : List ℕ := [3343, 3344, 3345, 3346, 3347, 3348, 3349, 3350, 3351, 3352, 3353, 3354, 3355, 3356, 3357, 3358]
def part2 : List ℕ := [3359, 3360, 3361, 3362, 3363, 3364, 3365, 3366, 3367, 3368, 3369, 3370, 3371, 3372, 3373, 3374]
def part3 : List ℕ := [3375, 3376, 3377, 3378, 3379, 3380, 3381, 3382, 3383, 3384, 3385, 3386, 3387, 3388, 3389, 3390]
def part4 : List ℕ := [3391, 3392, 3393, 3394, 3395, 3396, 3397, 3398, 3399, 3400, 3401, 3402, 3403, 3404, 3405, 3406]
def part5 : List ℕ := [3407, 3408, 3409, 3410, 3411, 3412, 3413, 3414, 3415, 3416, 3417, 3418, 3419, 3420, 3421, 3422]
def part6 : List ℕ := [3423, 3424, 3425, 3426, 3427, 3428, 3429, 3430, 3431, 3432, 3433, 3434, 3435, 3436, 3437, 3438]
def part7 : List ℕ := [3439, 3440, 3441, 3442, 3443, 3444, 3445, 3446, 3447, 3448, 3449, 3450, 3451, 3452, 3453, 3454]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 3327 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 3327 128).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 3327 3455 := isem_of_all desc 6703 3327 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_03327
