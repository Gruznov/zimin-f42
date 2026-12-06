import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_04731`: parents 4731 … 4858

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 4731 4859` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_04731
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨7424, by decide⟩),
  (.live ⟨7425, by decide⟩, .live ⟨7426, by decide⟩),
  (.live ⟨7427, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨7428, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨7429, by decide⟩),
  (.live ⟨7430, by decide⟩, .live ⟨7431, by decide⟩),
  (.live ⟨7432, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨7433, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨7434, by decide⟩),
  (.live ⟨7435, by decide⟩, .live ⟨7436, by decide⟩),
  (.live ⟨7437, by decide⟩, .live ⟨7438, by decide⟩),
  (.live ⟨7439, by decide⟩, .live ⟨7440, by decide⟩),
  (.live ⟨7441, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨7442, by decide⟩, .live ⟨7443, by decide⟩),
  (.live ⟨7444, by decide⟩, .live ⟨7445, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨7446, by decide⟩),
  (.live ⟨7447, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨7448, by decide⟩),
  (.live ⟨7449, by decide⟩, .live ⟨7450, by decide⟩),
  (.live ⟨7451, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨7452, by decide⟩, .live ⟨7453, by decide⟩),
  (.live ⟨7454, by decide⟩, .live ⟨7455, by decide⟩),
  (.live ⟨7456, by decide⟩, .live ⟨7457, by decide⟩),
  (.live ⟨7458, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨7459, by decide⟩, .live ⟨7460, by decide⟩),
  (.live ⟨7461, by decide⟩, .live ⟨7462, by decide⟩),
  (.live ⟨7463, by decide⟩, .live ⟨7464, by decide⟩),
  (.live ⟨7465, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨7466, by decide⟩, .live ⟨7467, by decide⟩),
  (.live ⟨7468, by decide⟩, .live ⟨7469, by decide⟩),
  (.live ⟨7470, by decide⟩, .live ⟨7471, by decide⟩),
  (.live ⟨7472, by decide⟩, .live ⟨7473, by decide⟩),
  (.live ⟨7474, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨7475, by decide⟩),
  (.live ⟨7476, by decide⟩, .live ⟨7477, by decide⟩),
  (.live ⟨7478, by decide⟩, .live ⟨7479, by decide⟩),
  (.live ⟨7480, by decide⟩, .live ⟨7481, by decide⟩),
  (.live ⟨7482, by decide⟩, .live ⟨7483, by decide⟩),
  (.live ⟨7484, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨7485, by decide⟩),
  (.live ⟨7486, by decide⟩, .live ⟨7487, by decide⟩),
  (.live ⟨7488, by decide⟩, .live ⟨7489, by decide⟩),
  (.live ⟨7490, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨7491, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨7492, by decide⟩),
  (.live ⟨7493, by decide⟩, .live ⟨7494, by decide⟩),
  (.live ⟨7495, by decide⟩, .live ⟨7496, by decide⟩),
  (.live ⟨7497, by decide⟩, .live ⟨7498, by decide⟩),
  (.live ⟨7499, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨7500, by decide⟩, .live ⟨7501, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨7502, by decide⟩),
  (.live ⟨7503, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨7504, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨7505, by decide⟩),
  (.live ⟨7506, by decide⟩, .live ⟨7507, by decide⟩),
  (.live ⟨7508, by decide⟩, .live ⟨7509, by decide⟩),
  (.live ⟨7510, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨7511, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨7512, by decide⟩),
  (.live ⟨7513, by decide⟩, .live ⟨7514, by decide⟩),
  (.live ⟨7515, by decide⟩, .live ⟨7516, by decide⟩),
  (.live ⟨7517, by decide⟩, .live ⟨7518, by decide⟩),
  (.live ⟨7519, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨7520, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨7521, by decide⟩, .live ⟨7522, by decide⟩),
  (.live ⟨7523, by decide⟩, .live ⟨7524, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨7525, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨7526, by decide⟩),
  (.live ⟨7527, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨7528, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨7529, by decide⟩, .live ⟨7530, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨7531, by decide⟩),
  (.live ⟨7532, by decide⟩, .live ⟨7533, by decide⟩),
  (.live ⟨7534, by decide⟩, .live ⟨7535, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨7536, by decide⟩),
  (.live ⟨7537, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨7538, by decide⟩, .live ⟨7539, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨7540, by decide⟩),
  (.live ⟨7541, by decide⟩, .live ⟨7542, by decide⟩),
  (.live ⟨7543, by decide⟩, .live ⟨7544, by decide⟩),
  (.live ⟨7545, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨7546, by decide⟩, .live ⟨7547, by decide⟩),
  (.live ⟨7548, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨7549, by decide⟩, .live ⟨7550, by decide⟩),
  (.live ⟨7551, by decide⟩, .live ⟨7552, by decide⟩),
  (.live ⟨7553, by decide⟩, .live ⟨7554, by decide⟩),
  (.live ⟨7555, by decide⟩, .live ⟨7556, by decide⟩),
  (.live ⟨7557, by decide⟩, .live ⟨7558, by decide⟩),
  (.live ⟨7559, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨7560, by decide⟩),
  (.live ⟨7561, by decide⟩, .live ⟨7562, by decide⟩),
  (.live ⟨7563, by decide⟩, .live ⟨7564, by decide⟩),
  (.live ⟨7565, by decide⟩, .live ⟨7566, by decide⟩),
  (.live ⟨7567, by decide⟩, .live ⟨7568, by decide⟩),
  (.live ⟨7569, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨7570, by decide⟩),
  (.live ⟨7571, by decide⟩, .live ⟨7572, by decide⟩),
  (.live ⟨7573, by decide⟩, .live ⟨7574, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨7575, by decide⟩),
  (.live ⟨7576, by decide⟩, .live ⟨7577, by decide⟩),
  (.live ⟨7578, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨7579, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨7580, by decide⟩),
  (.live ⟨7581, by decide⟩, .live ⟨7582, by decide⟩),
  (.live ⟨7583, by decide⟩, .live ⟨7584, by decide⟩),
  (.live ⟨7585, by decide⟩, .live ⟨7586, by decide⟩),
  (.live ⟨7587, by decide⟩, .live ⟨7588, by decide⟩),
  (.live ⟨7589, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨7590, by decide⟩, .live ⟨7591, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨7592, by decide⟩),
  (.live ⟨7593, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨7594, by decide⟩, .live ⟨7595, by decide⟩),
  (.live ⟨7596, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨7597, by decide⟩, .live ⟨7598, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨7599, by decide⟩),
  (.live ⟨7600, by decide⟩, .live ⟨7601, by decide⟩),
  (.live ⟨7602, by decide⟩, .live ⟨7603, by decide⟩),
  (.live ⟨7604, by decide⟩, .live ⟨7605, by decide⟩),
  (.live ⟨7606, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨7607, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨7608, by decide⟩, .live ⟨7609, by decide⟩),
  (.live ⟨7610, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨7611, by decide⟩),
  (.live ⟨7612, by decide⟩, .live ⟨7613, by decide⟩),
  (.live ⟨7614, by decide⟩, .live ⟨7615, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 4731 < data.size then data[k - 4731]'h else (.missing, .missing)
def part0 : List ℕ := [4731, 4732, 4733, 4734, 4735, 4736, 4737, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4745, 4746]
def part1 : List ℕ := [4747, 4748, 4749, 4750, 4751, 4752, 4753, 4754, 4755, 4756, 4757, 4758, 4759, 4760, 4761, 4762]
def part2 : List ℕ := [4763, 4764, 4765, 4766, 4767, 4768, 4769, 4770, 4771, 4772, 4773, 4774, 4775, 4776, 4777, 4778]
def part3 : List ℕ := [4779, 4780, 4781, 4782, 4783, 4784, 4785, 4786, 4787, 4788, 4789, 4790, 4791, 4792, 4793, 4794]
def part4 : List ℕ := [4795, 4796, 4797, 4798, 4799, 4800, 4801, 4802, 4803, 4804, 4805, 4806, 4807, 4808, 4809, 4810]
def part5 : List ℕ := [4811, 4812, 4813, 4814, 4815, 4816, 4817, 4818, 4819, 4820, 4821, 4822, 4823, 4824, 4825, 4826]
def part6 : List ℕ := [4827, 4828, 4829, 4830, 4831, 4832, 4833, 4834, 4835, 4836, 4837, 4838, 4839, 4840, 4841, 4842]
def part7 : List ℕ := [4843, 4844, 4845, 4846, 4847, 4848, 4849, 4850, 4851, 4852, 4853, 4854, 4855, 4856, 4857, 4858]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 4731 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 4731 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 4731 4859 := isem_of_all desc 10263 4731 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_04731
