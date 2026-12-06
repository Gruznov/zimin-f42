import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_03455`: parents 3455 … 3582

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 3455 3583` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_03455
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨5566, by decide⟩, .live ⟨5567, by decide⟩),
  (.live ⟨5568, by decide⟩, .live ⟨5569, by decide⟩),
  (.live ⟨5570, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨5571, by decide⟩),
  (.live ⟨5572, by decide⟩, .live ⟨5573, by decide⟩),
  (.live ⟨5574, by decide⟩, .live ⟨5575, by decide⟩),
  (.live ⟨5576, by decide⟩, .live ⟨5577, by decide⟩),
  (.live ⟨5578, by decide⟩, .live ⟨5579, by decide⟩),
  (.live ⟨5580, by decide⟩, .live ⟨5581, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨5582, by decide⟩),
  (.live ⟨5583, by decide⟩, .live ⟨5584, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨5585, by decide⟩),
  (.live ⟨5586, by decide⟩, .live ⟨5587, by decide⟩),
  (.live ⟨5588, by decide⟩, .live ⟨5589, by decide⟩),
  (.live ⟨5590, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨5591, by decide⟩, .live ⟨5592, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨5593, by decide⟩),
  (.live ⟨5594, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨5595, by decide⟩, .live ⟨5596, by decide⟩),
  (.live ⟨5597, by decide⟩, .live ⟨5598, by decide⟩),
  (.live ⟨5599, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨5600, by decide⟩, .live ⟨5601, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨5602, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨5603, by decide⟩),
  (.live ⟨5604, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨5605, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨5606, by decide⟩, .live ⟨5607, by decide⟩),
  (.live ⟨5608, by decide⟩, .live ⟨5609, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨5610, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨5611, by decide⟩),
  (.live ⟨5612, by decide⟩, .live ⟨5613, by decide⟩),
  (.live ⟨5614, by decide⟩, .live ⟨5615, by decide⟩),
  (.live ⟨5616, by decide⟩, .live ⟨5617, by decide⟩),
  (.live ⟨5618, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨5619, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨5620, by decide⟩),
  (.live ⟨5621, by decide⟩, .live ⟨5622, by decide⟩),
  (.live ⟨5623, by decide⟩, .live ⟨5624, by decide⟩),
  (.live ⟨5625, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨5626, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨5627, by decide⟩),
  (.live ⟨5628, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨5629, by decide⟩, .live ⟨5630, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨5631, by decide⟩),
  (.live ⟨5632, by decide⟩, .live ⟨5633, by decide⟩),
  (.live ⟨5634, by decide⟩, .live ⟨5635, by decide⟩),
  (.live ⟨5636, by decide⟩, .live ⟨5637, by decide⟩),
  (.live ⟨5638, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨5639, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨5640, by decide⟩),
  (.live ⟨5641, by decide⟩, .live ⟨5642, by decide⟩),
  (.live ⟨5643, by decide⟩, .live ⟨5644, by decide⟩),
  (.live ⟨5645, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨5646, by decide⟩),
  (.live ⟨5647, by decide⟩, .live ⟨5648, by decide⟩),
  (.live ⟨5649, by decide⟩, .live ⟨5650, by decide⟩),
  (.live ⟨5651, by decide⟩, .live ⟨5652, by decide⟩),
  (.live ⟨5653, by decide⟩, .live ⟨5654, by decide⟩),
  (.live ⟨5655, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨5656, by decide⟩),
  (.live ⟨5657, by decide⟩, .live ⟨5658, by decide⟩),
  (.live ⟨5659, by decide⟩, .live ⟨5660, by decide⟩),
  (.live ⟨5661, by decide⟩, .live ⟨5662, by decide⟩),
  (.live ⟨5663, by decide⟩, .live ⟨5664, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨5665, by decide⟩),
  (.live ⟨5666, by decide⟩, .live ⟨5667, by decide⟩),
  (.live ⟨5668, by decide⟩, .live ⟨5669, by decide⟩),
  (.live ⟨5670, by decide⟩, .live ⟨5671, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,false], .live ⟨5672, by decide⟩),
  (.live ⟨5673, by decide⟩, .live ⟨5674, by decide⟩),
  (.live ⟨5675, by decide⟩, .live ⟨5676, by decide⟩),
  (.live ⟨5677, by decide⟩, .live ⟨5678, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨5679, by decide⟩),
  (.live ⟨5680, by decide⟩, .live ⟨5681, by decide⟩),
  (.live ⟨5682, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨5683, by decide⟩),
  (.live ⟨5684, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨5685, by decide⟩, .live ⟨5686, by decide⟩),
  (.live ⟨5687, by decide⟩, .live ⟨5688, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨5689, by decide⟩),
  (.live ⟨5690, by decide⟩, .live ⟨5691, by decide⟩),
  (.live ⟨5692, by decide⟩, .live ⟨5693, by decide⟩),
  (.live ⟨5694, by decide⟩, .live ⟨5695, by decide⟩),
  (.live ⟨5696, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨5697, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨5698, by decide⟩),
  (.live ⟨5699, by decide⟩, .live ⟨5700, by decide⟩),
  (.live ⟨5701, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨5702, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨5703, by decide⟩),
  (.live ⟨5704, by decide⟩, .live ⟨5705, by decide⟩),
  (.live ⟨5706, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨5707, by decide⟩, .live ⟨5708, by decide⟩),
  (.live ⟨5709, by decide⟩, .live ⟨5710, by decide⟩),
  (.live ⟨5711, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨5712, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨5713, by decide⟩, .live ⟨5714, by decide⟩),
  (.live ⟨5715, by decide⟩, .live ⟨5716, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨5717, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨5718, by decide⟩),
  (.live ⟨5719, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨5720, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨5721, by decide⟩, .live ⟨5722, by decide⟩),
  (.live ⟨5723, by decide⟩, .live ⟨5724, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨5725, by decide⟩),
  (.live ⟨5726, by decide⟩, .live ⟨5727, by decide⟩),
  (.live ⟨5728, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨5729, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨5730, by decide⟩, .live ⟨5731, by decide⟩),
  (.live ⟨5732, by decide⟩, .live ⟨5733, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨5734, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨5735, by decide⟩, .live ⟨5736, by decide⟩),
  (.live ⟨5737, by decide⟩, .live ⟨5738, by decide⟩),
  (.live ⟨5739, by decide⟩, .live ⟨5740, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true]⟩ [false,true,true,false,false,false,true,false,true,true,false], .live ⟨5741, by decide⟩),
  (.live ⟨5742, by decide⟩, .live ⟨5743, by decide⟩),
  (.live ⟨5744, by decide⟩, .live ⟨5745, by decide⟩),
  (.live ⟨5746, by decide⟩, .live ⟨5747, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨5748, by decide⟩),
  (.live ⟨5749, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨5750, by decide⟩),
  (.live ⟨5751, by decide⟩, .live ⟨5752, by decide⟩),
  (.live ⟨5753, by decide⟩, .live ⟨5754, by decide⟩),
  (.live ⟨5755, by decide⟩, .live ⟨5756, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 3455 < data.size then data[k - 3455]'h else (.missing, .missing)
def part0 : List ℕ := [3455, 3456, 3457, 3458, 3459, 3460, 3461, 3462, 3463, 3464, 3465, 3466, 3467, 3468, 3469, 3470]
def part1 : List ℕ := [3471, 3472, 3473, 3474, 3475, 3476, 3477, 3478, 3479, 3480, 3481, 3482, 3483, 3484, 3485, 3486]
def part2 : List ℕ := [3487, 3488, 3489, 3490, 3491, 3492, 3493, 3494, 3495, 3496, 3497, 3498, 3499, 3500, 3501, 3502]
def part3 : List ℕ := [3503, 3504, 3505, 3506, 3507, 3508, 3509, 3510, 3511, 3512, 3513, 3514, 3515, 3516, 3517, 3518]
def part4 : List ℕ := [3519, 3520, 3521, 3522, 3523, 3524, 3525, 3526, 3527, 3528, 3529, 3530, 3531, 3532, 3533, 3534]
def part5 : List ℕ := [3535, 3536, 3537, 3538, 3539, 3540, 3541, 3542, 3543, 3544, 3545, 3546, 3547, 3548, 3549, 3550]
def part6 : List ℕ := [3551, 3552, 3553, 3554, 3555, 3556, 3557, 3558, 3559, 3560, 3561, 3562, 3563, 3564, 3565, 3566]
def part7 : List ℕ := [3567, 3568, 3569, 3570, 3571, 3572, 3573, 3574, 3575, 3576, 3577, 3578, 3579, 3580, 3581, 3582]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 3455 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 3455 128).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 3455 3583 := isem_of_all desc 6703 3455 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_03455
