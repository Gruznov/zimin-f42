import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_04603`: parents 4603 … 4730

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 4603 4731` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_04603
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨7237, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨7238, by decide⟩, .live ⟨7239, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨7240, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨7241, by decide⟩),
  (.live ⟨7242, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨7243, by decide⟩, .live ⟨7244, by decide⟩),
  (.live ⟨7245, by decide⟩, .live ⟨7246, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨7247, by decide⟩),
  (.live ⟨7248, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨7249, by decide⟩, .live ⟨7250, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨7251, by decide⟩),
  (.live ⟨7252, by decide⟩, .live ⟨7253, by decide⟩),
  (.live ⟨7254, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨7255, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨7256, by decide⟩),
  (.live ⟨7257, by decide⟩, .live ⟨7258, by decide⟩),
  (.live ⟨7259, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨7260, by decide⟩, .live ⟨7261, by decide⟩),
  (.live ⟨7262, by decide⟩, .live ⟨7263, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨7264, by decide⟩),
  (.live ⟨7265, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨7266, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨7267, by decide⟩, .live ⟨7268, by decide⟩),
  (.live ⟨7269, by decide⟩, .live ⟨7270, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨7271, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨7272, by decide⟩),
  (.live ⟨7273, by decide⟩, .live ⟨7274, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,true,false], .live ⟨7275, by decide⟩),
  (.live ⟨7276, by decide⟩, .live ⟨7277, by decide⟩),
  (.live ⟨7278, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨7279, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨7280, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨7281, by decide⟩),
  (.live ⟨7282, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨7283, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨7284, by decide⟩, .live ⟨7285, by decide⟩),
  (.live ⟨7286, by decide⟩, .live ⟨7287, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨7288, by decide⟩),
  (.live ⟨7289, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨7290, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨7291, by decide⟩, .live ⟨7292, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨7293, by decide⟩),
  (.live ⟨7294, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨7295, by decide⟩, .live ⟨7296, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨7297, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨7298, by decide⟩),
  (.live ⟨7299, by decide⟩, .live ⟨7300, by decide⟩),
  (.live ⟨7301, by decide⟩, .live ⟨7302, by decide⟩),
  (.live ⟨7303, by decide⟩, .live ⟨7304, by decide⟩),
  (.live ⟨7305, by decide⟩, .live ⟨7306, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,true,false], .live ⟨7307, by decide⟩),
  (.live ⟨7308, by decide⟩, .live ⟨7309, by decide⟩),
  (.live ⟨7310, by decide⟩, .live ⟨7311, by decide⟩),
  (.live ⟨7312, by decide⟩, .live ⟨7313, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,true,false], .live ⟨7314, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨7315, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨7316, by decide⟩),
  (.live ⟨7317, by decide⟩, .live ⟨7318, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨7319, by decide⟩),
  (.live ⟨7320, by decide⟩, .live ⟨7321, by decide⟩),
  (.live ⟨7322, by decide⟩, .live ⟨7323, by decide⟩),
  (.live ⟨7324, by decide⟩, .live ⟨7325, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨7326, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨7327, by decide⟩),
  (.live ⟨7328, by decide⟩, .live ⟨7329, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨7330, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true]⟩ [false,true,true,false,false,false,true,false,true,false,true,true,false], .live ⟨7331, by decide⟩),
  (.live ⟨7332, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨7333, by decide⟩, .live ⟨7334, by decide⟩),
  (.live ⟨7335, by decide⟩, .live ⟨7336, by decide⟩),
  (.live ⟨7337, by decide⟩, .live ⟨7338, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨7339, by decide⟩),
  (.live ⟨7340, by decide⟩, .live ⟨7341, by decide⟩),
  (.live ⟨7342, by decide⟩, .live ⟨7343, by decide⟩),
  (.live ⟨7344, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨7345, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨7346, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .live ⟨7347, by decide⟩),
  (.live ⟨7348, by decide⟩, .live ⟨7349, by decide⟩),
  (.live ⟨7350, by decide⟩, .live ⟨7351, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,false], .live ⟨7352, by decide⟩),
  (.live ⟨7353, by decide⟩, .live ⟨7354, by decide⟩),
  (.live ⟨7355, by decide⟩, .live ⟨7356, by decide⟩),
  (.live ⟨7357, by decide⟩, .live ⟨7358, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨7359, by decide⟩),
  (.live ⟨7360, by decide⟩, .live ⟨7361, by decide⟩),
  (.live ⟨7362, by decide⟩, .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨7363, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨7364, by decide⟩, .live ⟨7365, by decide⟩),
  (.live ⟨7366, by decide⟩, .live ⟨7367, by decide⟩),
  (.live ⟨7368, by decide⟩, .live ⟨7369, by decide⟩),
  (.live ⟨7370, by decide⟩, .live ⟨7371, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨7372, by decide⟩),
  (.live ⟨7373, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨7374, by decide⟩, .live ⟨7375, by decide⟩),
  (.live ⟨7376, by decide⟩, .live ⟨7377, by decide⟩),
  (.live ⟨7378, by decide⟩, .live ⟨7379, by decide⟩),
  (.live ⟨7380, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨7381, by decide⟩),
  (.live ⟨7382, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨7383, by decide⟩, .live ⟨7384, by decide⟩),
  (.live ⟨7385, by decide⟩, .live ⟨7386, by decide⟩),
  (.live ⟨7387, by decide⟩, .live ⟨7388, by decide⟩),
  (.live ⟨7389, by decide⟩, .cut ⟨[true], [false,false], [true,true,false]⟩ [true,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨7390, by decide⟩, .live ⟨7391, by decide⟩),
  (.live ⟨7392, by decide⟩, .live ⟨7393, by decide⟩),
  (.live ⟨7394, by decide⟩, .live ⟨7395, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨7396, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨7397, by decide⟩, .live ⟨7398, by decide⟩),
  (.live ⟨7399, by decide⟩, .live ⟨7400, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨7401, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .live ⟨7402, by decide⟩),
  (.live ⟨7403, by decide⟩, .live ⟨7404, by decide⟩),
  (.live ⟨7405, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨7406, by decide⟩, .live ⟨7407, by decide⟩),
  (.live ⟨7408, by decide⟩, .live ⟨7409, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨7410, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .live ⟨7411, by decide⟩),
  (.live ⟨7412, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨7413, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨7414, by decide⟩, .live ⟨7415, by decide⟩),
  (.live ⟨7416, by decide⟩, .live ⟨7417, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨7418, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,false], .live ⟨7419, by decide⟩),
  (.live ⟨7420, by decide⟩, .live ⟨7421, by decide⟩),
  (.live ⟨7422, by decide⟩, .live ⟨7423, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 4603 < data.size then data[k - 4603]'h else (.missing, .missing)
def part0 : List ℕ := [4603, 4604, 4605, 4606, 4607, 4608, 4609, 4610, 4611, 4612, 4613, 4614, 4615, 4616, 4617, 4618]
def part1 : List ℕ := [4619, 4620, 4621, 4622, 4623, 4624, 4625, 4626, 4627, 4628, 4629, 4630, 4631, 4632, 4633, 4634]
def part2 : List ℕ := [4635, 4636, 4637, 4638, 4639, 4640, 4641, 4642, 4643, 4644, 4645, 4646, 4647, 4648, 4649, 4650]
def part3 : List ℕ := [4651, 4652, 4653, 4654, 4655, 4656, 4657, 4658, 4659, 4660, 4661, 4662, 4663, 4664, 4665, 4666]
def part4 : List ℕ := [4667, 4668, 4669, 4670, 4671, 4672, 4673, 4674, 4675, 4676, 4677, 4678, 4679, 4680, 4681, 4682]
def part5 : List ℕ := [4683, 4684, 4685, 4686, 4687, 4688, 4689, 4690, 4691, 4692, 4693, 4694, 4695, 4696, 4697, 4698]
def part6 : List ℕ := [4699, 4700, 4701, 4702, 4703, 4704, 4705, 4706, 4707, 4708, 4709, 4710, 4711, 4712, 4713, 4714]
def part7 : List ℕ := [4715, 4716, 4717, 4718, 4719, 4720, 4721, 4722, 4723, 4724, 4725, 4726, 4727, 4728, 4729, 4730]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 4603 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 4603 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 4603 4731 := isem_of_all desc 10263 4603 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_04603
