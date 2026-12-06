import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_09775`: parents 9775 … 9902

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 9775 9903` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_09775
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨14474, by decide⟩, .live ⟨14475, by decide⟩),
  (.live ⟨14476, by decide⟩, .live ⟨14477, by decide⟩),
  (.live ⟨14478, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨14479, by decide⟩),
  (.live ⟨14480, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨14481, by decide⟩, .live ⟨14482, by decide⟩),
  (.live ⟨14483, by decide⟩, .live ⟨14484, by decide⟩),
  (.live ⟨14485, by decide⟩, .live ⟨14486, by decide⟩),
  (.live ⟨14487, by decide⟩, .live ⟨14488, by decide⟩),
  (.live ⟨14489, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨14490, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨14491, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .live ⟨14492, by decide⟩),
  (.live ⟨14493, by decide⟩, .live ⟨14494, by decide⟩),
  (.live ⟨14495, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨14496, by decide⟩, .live ⟨14497, by decide⟩),
  (.live ⟨14498, by decide⟩, .live ⟨14499, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨14500, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .live ⟨14501, by decide⟩),
  (.live ⟨14502, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨14503, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨14504, by decide⟩, .live ⟨14505, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨14506, by decide⟩),
  (.live ⟨14507, by decide⟩, .live ⟨14508, by decide⟩),
  (.live ⟨14509, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨14510, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨14511, by decide⟩),
  (.live ⟨14512, by decide⟩, .live ⟨14513, by decide⟩),
  (.live ⟨14514, by decide⟩, .live ⟨14515, by decide⟩),
  (.live ⟨14516, by decide⟩, .live ⟨14517, by decide⟩),
  (.live ⟨14518, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨14519, by decide⟩, .live ⟨14520, by decide⟩),
  (.live ⟨14521, by decide⟩, .live ⟨14522, by decide⟩),
  (.live ⟨14523, by decide⟩, .live ⟨14524, by decide⟩),
  (.live ⟨14525, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨14526, by decide⟩, .live ⟨14527, by decide⟩),
  (.live ⟨14528, by decide⟩, .live ⟨14529, by decide⟩),
  (.live ⟨14530, by decide⟩, .live ⟨14531, by decide⟩),
  (.live ⟨14532, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨14533, by decide⟩, .live ⟨14534, by decide⟩),
  (.live ⟨14535, by decide⟩, .live ⟨14536, by decide⟩),
  (.live ⟨14537, by decide⟩, .live ⟨14538, by decide⟩),
  (.live ⟨14539, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.live ⟨14540, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨14541, by decide⟩),
  (.live ⟨14542, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨14543, by decide⟩, .live ⟨14544, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨14545, by decide⟩),
  (.live ⟨14546, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.live ⟨14547, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨14548, by decide⟩, .live ⟨14549, by decide⟩),
  (.live ⟨14550, by decide⟩, .live ⟨14551, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨14552, by decide⟩),
  (.live ⟨14553, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨14554, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨14555, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨14556, by decide⟩, .live ⟨14557, by decide⟩),
  (.live ⟨14558, by decide⟩, .live ⟨14559, by decide⟩),
  (.live ⟨14560, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,false,true]),
  (.live ⟨14561, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨14562, by decide⟩, .live ⟨14563, by decide⟩),
  (.live ⟨14564, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.live ⟨14565, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨14566, by decide⟩),
  (.live ⟨14567, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.live ⟨14568, by decide⟩, .live ⟨14569, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨14570, by decide⟩),
  (.live ⟨14571, by decide⟩, .live ⟨14572, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨14573, by decide⟩),
  (.live ⟨14574, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.live ⟨14575, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨14576, by decide⟩, .live ⟨14577, by decide⟩),
  (.live ⟨14578, by decide⟩, .live ⟨14579, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨14580, by decide⟩),
  (.live ⟨14581, by decide⟩, .live ⟨14582, by decide⟩),
  (.live ⟨14583, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.live ⟨14584, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨14585, by decide⟩),
  (.live ⟨14586, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨14587, by decide⟩, .live ⟨14588, by decide⟩),
  (.live ⟨14589, by decide⟩, .live ⟨14590, by decide⟩),
  (.live ⟨14591, by decide⟩, .live ⟨14592, by decide⟩),
  (.live ⟨14593, by decide⟩, .live ⟨14594, by decide⟩),
  (.live ⟨14595, by decide⟩, .live ⟨14596, by decide⟩),
  (.live ⟨14597, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,true]),
  (.live ⟨14598, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨14599, by decide⟩, .live ⟨14600, by decide⟩),
  (.live ⟨14601, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨14602, by decide⟩, .live ⟨14603, by decide⟩),
  (.live ⟨14604, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨14605, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨14606, by decide⟩),
  (.live ⟨14607, by decide⟩, .live ⟨14608, by decide⟩),
  (.live ⟨14609, by decide⟩, .live ⟨14610, by decide⟩),
  (.live ⟨14611, by decide⟩, .live ⟨14612, by decide⟩),
  (.live ⟨14613, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨14614, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨14615, by decide⟩),
  (.live ⟨14616, by decide⟩, .live ⟨14617, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨14618, by decide⟩),
  (.live ⟨14619, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨14620, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨14621, by decide⟩),
  (.live ⟨14622, by decide⟩, .live ⟨14623, by decide⟩),
  (.live ⟨14624, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨14625, by decide⟩),
  (.live ⟨14626, by decide⟩, .live ⟨14627, by decide⟩),
  (.live ⟨14628, by decide⟩, .live ⟨14629, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨14630, by decide⟩),
  (.live ⟨14631, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨14632, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨14633, by decide⟩),
  (.live ⟨14634, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,false,true,true,true]),
  (.live ⟨14635, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨14636, by decide⟩),
  (.live ⟨14637, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨14638, by decide⟩),
  (.live ⟨14639, by decide⟩, .live ⟨14640, by decide⟩),
  (.live ⟨14641, by decide⟩, .live ⟨14642, by decide⟩),
  (.live ⟨14643, by decide⟩, .live ⟨14644, by decide⟩),
  (.live ⟨14645, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨14646, by decide⟩),
  (.live ⟨14647, by decide⟩, .live ⟨14648, by decide⟩),
  (.live ⟨14649, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨14650, by decide⟩, .live ⟨14651, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 9775 < data.size then data[k - 9775]'h else (.missing, .missing)
def part0 : List ℕ := [9775, 9776, 9777, 9778, 9779, 9780, 9781, 9782, 9783, 9784, 9785, 9786, 9787, 9788, 9789, 9790]
def part1 : List ℕ := [9791, 9792, 9793, 9794, 9795, 9796, 9797, 9798, 9799, 9800, 9801, 9802, 9803, 9804, 9805, 9806]
def part2 : List ℕ := [9807, 9808, 9809, 9810, 9811, 9812, 9813, 9814, 9815, 9816, 9817, 9818, 9819, 9820, 9821, 9822]
def part3 : List ℕ := [9823, 9824, 9825, 9826, 9827, 9828, 9829, 9830, 9831, 9832, 9833, 9834, 9835, 9836, 9837, 9838]
def part4 : List ℕ := [9839, 9840, 9841, 9842, 9843, 9844, 9845, 9846, 9847, 9848, 9849, 9850, 9851, 9852, 9853, 9854]
def part5 : List ℕ := [9855, 9856, 9857, 9858, 9859, 9860, 9861, 9862, 9863, 9864, 9865, 9866, 9867, 9868, 9869, 9870]
def part6 : List ℕ := [9871, 9872, 9873, 9874, 9875, 9876, 9877, 9878, 9879, 9880, 9881, 9882, 9883, 9884, 9885, 9886]
def part7 : List ℕ := [9887, 9888, 9889, 9890, 9891, 9892, 9893, 9894, 9895, 9896, 9897, 9898, 9899, 9900, 9901, 9902]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 9775 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 9775 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 9775 9903 := isem_of_all desc 15115 9775 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_09775
