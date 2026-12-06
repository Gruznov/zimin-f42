import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B12_04095`: parents 4095 … 4218

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 6703
(`brOkD desc 6703`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 6703 4095 4219` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B12_04095
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨6514, by decide⟩, .live ⟨6515, by decide⟩),
  (.live ⟨6516, by decide⟩, .live ⟨6517, by decide⟩),
  (.live ⟨6518, by decide⟩, .live ⟨6519, by decide⟩),
  (.live ⟨6520, by decide⟩, .live ⟨6521, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨6522, by decide⟩),
  (.live ⟨6523, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨6524, by decide⟩, .live ⟨6525, by decide⟩),
  (.live ⟨6526, by decide⟩, .live ⟨6527, by decide⟩),
  (.live ⟨6528, by decide⟩, .live ⟨6529, by decide⟩),
  (.live ⟨6530, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨6531, by decide⟩),
  (.live ⟨6532, by decide⟩, .live ⟨6533, by decide⟩),
  (.live ⟨6534, by decide⟩, .live ⟨6535, by decide⟩),
  (.live ⟨6536, by decide⟩, .live ⟨6537, by decide⟩),
  (.live ⟨6538, by decide⟩, .live ⟨6539, by decide⟩),
  (.live ⟨6540, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨6541, by decide⟩),
  (.live ⟨6542, by decide⟩, .live ⟨6543, by decide⟩),
  (.live ⟨6544, by decide⟩, .live ⟨6545, by decide⟩),
  (.live ⟨6546, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨6547, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨6548, by decide⟩),
  (.live ⟨6549, by decide⟩, .live ⟨6550, by decide⟩),
  (.live ⟨6551, by decide⟩, .live ⟨6552, by decide⟩),
  (.live ⟨6553, by decide⟩, .live ⟨6554, by decide⟩),
  (.live ⟨6555, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨6556, by decide⟩, .live ⟨6557, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨6558, by decide⟩),
  (.live ⟨6559, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨6560, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨6561, by decide⟩),
  (.live ⟨6562, by decide⟩, .live ⟨6563, by decide⟩),
  (.live ⟨6564, by decide⟩, .live ⟨6565, by decide⟩),
  (.live ⟨6566, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨6567, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨6568, by decide⟩),
  (.live ⟨6569, by decide⟩, .live ⟨6570, by decide⟩),
  (.live ⟨6571, by decide⟩, .live ⟨6572, by decide⟩),
  (.live ⟨6573, by decide⟩, .live ⟨6574, by decide⟩),
  (.live ⟨6575, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨6576, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨6577, by decide⟩, .live ⟨6578, by decide⟩),
  (.live ⟨6579, by decide⟩, .live ⟨6580, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨6581, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨6582, by decide⟩),
  (.live ⟨6583, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨6584, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨6585, by decide⟩, .live ⟨6586, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨6587, by decide⟩),
  (.live ⟨6588, by decide⟩, .live ⟨6589, by decide⟩),
  (.live ⟨6590, by decide⟩, .live ⟨6591, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨6592, by decide⟩),
  (.live ⟨6593, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨6594, by decide⟩, .live ⟨6595, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨6596, by decide⟩),
  (.live ⟨6597, by decide⟩, .live ⟨6598, by decide⟩),
  (.live ⟨6599, by decide⟩, .live ⟨6600, by decide⟩),
  (.live ⟨6601, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨6602, by decide⟩, .live ⟨6603, by decide⟩),
  (.live ⟨6604, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨6605, by decide⟩, .live ⟨6606, by decide⟩),
  (.live ⟨6607, by decide⟩, .live ⟨6608, by decide⟩),
  (.live ⟨6609, by decide⟩, .live ⟨6610, by decide⟩),
  (.live ⟨6611, by decide⟩, .live ⟨6612, by decide⟩),
  (.live ⟨6613, by decide⟩, .live ⟨6614, by decide⟩),
  (.live ⟨6615, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨6616, by decide⟩),
  (.live ⟨6617, by decide⟩, .live ⟨6618, by decide⟩),
  (.live ⟨6619, by decide⟩, .live ⟨6620, by decide⟩),
  (.live ⟨6621, by decide⟩, .live ⟨6622, by decide⟩),
  (.live ⟨6623, by decide⟩, .live ⟨6624, by decide⟩),
  (.live ⟨6625, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨6626, by decide⟩),
  (.live ⟨6627, by decide⟩, .live ⟨6628, by decide⟩),
  (.live ⟨6629, by decide⟩, .live ⟨6630, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨6631, by decide⟩),
  (.live ⟨6632, by decide⟩, .live ⟨6633, by decide⟩),
  (.live ⟨6634, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨6635, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨6636, by decide⟩),
  (.live ⟨6637, by decide⟩, .live ⟨6638, by decide⟩),
  (.live ⟨6639, by decide⟩, .live ⟨6640, by decide⟩),
  (.live ⟨6641, by decide⟩, .live ⟨6642, by decide⟩),
  (.live ⟨6643, by decide⟩, .live ⟨6644, by decide⟩),
  (.live ⟨6645, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨6646, by decide⟩, .live ⟨6647, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨6648, by decide⟩),
  (.live ⟨6649, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨6650, by decide⟩, .live ⟨6651, by decide⟩),
  (.live ⟨6652, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨6653, by decide⟩, .live ⟨6654, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨6655, by decide⟩),
  (.live ⟨6656, by decide⟩, .live ⟨6657, by decide⟩),
  (.live ⟨6658, by decide⟩, .live ⟨6659, by decide⟩),
  (.live ⟨6660, by decide⟩, .live ⟨6661, by decide⟩),
  (.live ⟨6662, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨6663, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨6664, by decide⟩, .live ⟨6665, by decide⟩),
  (.live ⟨6666, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨6667, by decide⟩),
  (.live ⟨6668, by decide⟩, .live ⟨6669, by decide⟩),
  (.live ⟨6670, by decide⟩, .live ⟨6671, by decide⟩),
  (.live ⟨6672, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨6673, by decide⟩),
  (.live ⟨6674, by decide⟩, .live ⟨6675, by decide⟩),
  (.live ⟨6676, by decide⟩, .live ⟨6677, by decide⟩),
  (.live ⟨6678, by decide⟩, .live ⟨6679, by decide⟩),
  (.live ⟨6680, by decide⟩, .live ⟨6681, by decide⟩),
  (.live ⟨6682, by decide⟩, .live ⟨6683, by decide⟩),
  (.live ⟨6684, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨6685, by decide⟩, .live ⟨6686, by decide⟩),
  (.live ⟨6687, by decide⟩, .live ⟨6688, by decide⟩),
  (.live ⟨6689, by decide⟩, .live ⟨6690, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨6691, by decide⟩),
  (.live ⟨6692, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨6693, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.live ⟨6694, by decide⟩, .live ⟨6695, by decide⟩),
  (.live ⟨6696, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨6697, by decide⟩, .live ⟨6698, by decide⟩),
  (.live ⟨6699, by decide⟩, .live ⟨6700, by decide⟩),
  (.live ⟨6701, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨6702, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 4095 < data.size then data[k - 4095]'h else (.missing, .missing)
def part0 : List ℕ := [4095, 4096, 4097, 4098, 4099, 4100, 4101, 4102, 4103, 4104, 4105, 4106, 4107, 4108, 4109, 4110]
def part1 : List ℕ := [4111, 4112, 4113, 4114, 4115, 4116, 4117, 4118, 4119, 4120, 4121, 4122, 4123, 4124, 4125, 4126]
def part2 : List ℕ := [4127, 4128, 4129, 4130, 4131, 4132, 4133, 4134, 4135, 4136, 4137, 4138, 4139, 4140, 4141, 4142]
def part3 : List ℕ := [4143, 4144, 4145, 4146, 4147, 4148, 4149, 4150, 4151, 4152, 4153, 4154, 4155, 4156, 4157, 4158]
def part4 : List ℕ := [4159, 4160, 4161, 4162, 4163, 4164, 4165, 4166, 4167, 4168, 4169, 4170, 4171, 4172, 4173, 4174]
def part5 : List ℕ := [4175, 4176, 4177, 4178, 4179, 4180, 4181, 4182, 4183, 4184, 4185, 4186, 4187, 4188, 4189, 4190]
def part6 : List ℕ := [4191, 4192, 4193, 4194, 4195, 4196, 4197, 4198, 4199, 4200, 4201, 4202, 4203, 4204, 4205, 4206]
def part7 : List ℕ := [4207, 4208, 4209, 4210, 4211, 4212, 4213, 4214, 4215, 4216, 4217, 4218]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 4095 124 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 6703) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 6703) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 6703) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 6703) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 6703) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 6703) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 6703) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 6703) = true := by decide +kernel
theorem chunk_checked : (List.range' 4095 124).all (brOkD desc 6703) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 6703) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 6703) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 6703) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 6703) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 6703) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 6703) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 6703) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 6703 4095 4219 := isem_of_all desc 6703 4095 124 chunk_checked
end Zimin.F42.Z3Tree.Checks.B12_04095
