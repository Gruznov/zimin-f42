import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_04859`: parents 4859 … 4986

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 4859 4987` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_04859
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨7616, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨7617, by decide⟩),
  (.live ⟨7618, by decide⟩, .live ⟨7619, by decide⟩),
  (.live ⟨7620, by decide⟩, .live ⟨7621, by decide⟩),
  (.live ⟨7622, by decide⟩, .live ⟨7623, by decide⟩),
  (.live ⟨7624, by decide⟩, .live ⟨7625, by decide⟩),
  (.live ⟨7626, by decide⟩, .live ⟨7627, by decide⟩),
  (.live ⟨7628, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨7629, by decide⟩, .live ⟨7630, by decide⟩),
  (.live ⟨7631, by decide⟩, .live ⟨7632, by decide⟩),
  (.live ⟨7633, by decide⟩, .live ⟨7634, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨7635, by decide⟩),
  (.live ⟨7636, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨7637, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.live ⟨7638, by decide⟩, .live ⟨7639, by decide⟩),
  (.live ⟨7640, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨7641, by decide⟩, .live ⟨7642, by decide⟩),
  (.live ⟨7643, by decide⟩, .live ⟨7644, by decide⟩),
  (.live ⟨7645, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨7646, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨7647, by decide⟩, .live ⟨7648, by decide⟩),
  (.live ⟨7649, by decide⟩, .live ⟨7650, by decide⟩),
  (.live ⟨7651, by decide⟩, .live ⟨7652, by decide⟩),
  (.live ⟨7653, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨7654, by decide⟩, .live ⟨7655, by decide⟩),
  (.live ⟨7656, by decide⟩, .live ⟨7657, by decide⟩),
  (.live ⟨7658, by decide⟩, .live ⟨7659, by decide⟩),
  (.live ⟨7660, by decide⟩, .live ⟨7661, by decide⟩),
  (.live ⟨7662, by decide⟩, .live ⟨7663, by decide⟩),
  (.live ⟨7664, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨7665, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨7666, by decide⟩, .live ⟨7667, by decide⟩),
  (.live ⟨7668, by decide⟩, .live ⟨7669, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨7670, by decide⟩),
  (.live ⟨7671, by decide⟩, .live ⟨7672, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨7673, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,false], .live ⟨7674, by decide⟩),
  (.live ⟨7675, by decide⟩, .live ⟨7676, by decide⟩),
  (.live ⟨7677, by decide⟩, .live ⟨7678, by decide⟩),
  (.live ⟨7679, by decide⟩, .live ⟨7680, by decide⟩),
  (.live ⟨7681, by decide⟩, .live ⟨7682, by decide⟩),
  (.live ⟨7683, by decide⟩, .live ⟨7684, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨7685, by decide⟩),
  (.live ⟨7686, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨7687, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨7688, by decide⟩),
  (.live ⟨7689, by decide⟩, .live ⟨7690, by decide⟩),
  (.live ⟨7691, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨7692, by decide⟩, .live ⟨7693, by decide⟩),
  (.live ⟨7694, by decide⟩, .live ⟨7695, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨7696, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨7697, by decide⟩),
  (.live ⟨7698, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨7699, by decide⟩, .live ⟨7700, by decide⟩),
  (.live ⟨7701, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨7702, by decide⟩, .live ⟨7703, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨7704, by decide⟩),
  (.live ⟨7705, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨7706, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨7707, by decide⟩),
  (.live ⟨7708, by decide⟩, .live ⟨7709, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨7710, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,true,false], .live ⟨7711, by decide⟩),
  (.live ⟨7712, by decide⟩, .live ⟨7713, by decide⟩),
  (.live ⟨7714, by decide⟩, .live ⟨7715, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,false,false,true,false], .live ⟨7716, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨7717, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨7718, by decide⟩),
  (.live ⟨7719, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨7720, by decide⟩, .live ⟨7721, by decide⟩),
  (.live ⟨7722, by decide⟩, .live ⟨7723, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨7724, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨7725, by decide⟩),
  (.live ⟨7726, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨7727, by decide⟩, .live ⟨7728, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨7729, by decide⟩),
  (.live ⟨7730, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨7731, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨7732, by decide⟩),
  (.live ⟨7733, by decide⟩, .live ⟨7734, by decide⟩),
  (.live ⟨7735, by decide⟩, .live ⟨7736, by decide⟩),
  (.live ⟨7737, by decide⟩, .live ⟨7738, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨7739, by decide⟩),
  (.live ⟨7740, by decide⟩, .live ⟨7741, by decide⟩),
  (.live ⟨7742, by decide⟩, .live ⟨7743, by decide⟩),
  (.live ⟨7744, by decide⟩, .live ⟨7745, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,false], .live ⟨7746, by decide⟩),
  (.live ⟨7747, by decide⟩, .live ⟨7748, by decide⟩),
  (.live ⟨7749, by decide⟩, .live ⟨7750, by decide⟩),
  (.live ⟨7751, by decide⟩, .live ⟨7752, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨7753, by decide⟩),
  (.live ⟨7754, by decide⟩, .live ⟨7755, by decide⟩),
  (.live ⟨7756, by decide⟩, .live ⟨7757, by decide⟩),
  (.live ⟨7758, by decide⟩, .live ⟨7759, by decide⟩),
  (.live ⟨7760, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨7761, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨7762, by decide⟩),
  (.live ⟨7763, by decide⟩, .live ⟨7764, by decide⟩),
  (.live ⟨7765, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨7766, by decide⟩, .live ⟨7767, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨7768, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨7769, by decide⟩),
  (.live ⟨7770, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨7771, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨7772, by decide⟩, .live ⟨7773, by decide⟩),
  (.live ⟨7774, by decide⟩, .live ⟨7775, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨7776, by decide⟩),
  (.live ⟨7777, by decide⟩, .live ⟨7778, by decide⟩),
  (.live ⟨7779, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨7780, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨7781, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨7782, by decide⟩),
  (.live ⟨7783, by decide⟩, .live ⟨7784, by decide⟩),
  (.live ⟨7785, by decide⟩, .live ⟨7786, by decide⟩),
  (.live ⟨7787, by decide⟩, .live ⟨7788, by decide⟩),
  (.live ⟨7789, by decide⟩, .live ⟨7790, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨7791, by decide⟩),
  (.live ⟨7792, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨7793, by decide⟩),
  (.live ⟨7794, by decide⟩, .live ⟨7795, by decide⟩),
  (.live ⟨7796, by decide⟩, .live ⟨7797, by decide⟩),
  (.live ⟨7798, by decide⟩, .live ⟨7799, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,true,false], .live ⟨7800, by decide⟩),
  (.live ⟨7801, by decide⟩, .live ⟨7802, by decide⟩),
  (.live ⟨7803, by decide⟩, .live ⟨7804, by decide⟩),
  (.live ⟨7805, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 4859 < data.size then data[k - 4859]'h else (.missing, .missing)
def part0 : List ℕ := [4859, 4860, 4861, 4862, 4863, 4864, 4865, 4866, 4867, 4868, 4869, 4870, 4871, 4872, 4873, 4874]
def part1 : List ℕ := [4875, 4876, 4877, 4878, 4879, 4880, 4881, 4882, 4883, 4884, 4885, 4886, 4887, 4888, 4889, 4890]
def part2 : List ℕ := [4891, 4892, 4893, 4894, 4895, 4896, 4897, 4898, 4899, 4900, 4901, 4902, 4903, 4904, 4905, 4906]
def part3 : List ℕ := [4907, 4908, 4909, 4910, 4911, 4912, 4913, 4914, 4915, 4916, 4917, 4918, 4919, 4920, 4921, 4922]
def part4 : List ℕ := [4923, 4924, 4925, 4926, 4927, 4928, 4929, 4930, 4931, 4932, 4933, 4934, 4935, 4936, 4937, 4938]
def part5 : List ℕ := [4939, 4940, 4941, 4942, 4943, 4944, 4945, 4946, 4947, 4948, 4949, 4950, 4951, 4952, 4953, 4954]
def part6 : List ℕ := [4955, 4956, 4957, 4958, 4959, 4960, 4961, 4962, 4963, 4964, 4965, 4966, 4967, 4968, 4969, 4970]
def part7 : List ℕ := [4971, 4972, 4973, 4974, 4975, 4976, 4977, 4978, 4979, 4980, 4981, 4982, 4983, 4984, 4985, 4986]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 4859 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 4859 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 4859 4987 := isem_of_all desc 10263 4859 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_04859
