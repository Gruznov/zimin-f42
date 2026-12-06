import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_05755`: parents 5755 … 5882

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 5755 5883` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_05755
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨8909, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨8910, by decide⟩, .live ⟨8911, by decide⟩),
  (.live ⟨8912, by decide⟩, .live ⟨8913, by decide⟩),
  (.live ⟨8914, by decide⟩, .live ⟨8915, by decide⟩),
  (.live ⟨8916, by decide⟩, .live ⟨8917, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨8918, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨8919, by decide⟩, .live ⟨8920, by decide⟩),
  (.live ⟨8921, by decide⟩, .live ⟨8922, by decide⟩),
  (.live ⟨8923, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8924, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨8925, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .live ⟨8926, by decide⟩),
  (.live ⟨8927, by decide⟩, .live ⟨8928, by decide⟩),
  (.live ⟨8929, by decide⟩, .live ⟨8930, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8931, by decide⟩),
  (.live ⟨8932, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨8933, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨8934, by decide⟩, .live ⟨8935, by decide⟩),
  (.live ⟨8936, by decide⟩, .live ⟨8937, by decide⟩),
  (.live ⟨8938, by decide⟩, .live ⟨8939, by decide⟩),
  (.live ⟨8940, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨8941, by decide⟩),
  (.live ⟨8942, by decide⟩, .live ⟨8943, by decide⟩),
  (.live ⟨8944, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8945, by decide⟩, .live ⟨8946, by decide⟩),
  (.live ⟨8947, by decide⟩, .live ⟨8948, by decide⟩),
  (.live ⟨8949, by decide⟩, .live ⟨8950, by decide⟩),
  (.live ⟨8951, by decide⟩, .live ⟨8952, by decide⟩),
  (.live ⟨8953, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨8954, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨8955, by decide⟩, .live ⟨8956, by decide⟩),
  (.live ⟨8957, by decide⟩, .live ⟨8958, by decide⟩),
  (.live ⟨8959, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨8960, by decide⟩, .live ⟨8961, by decide⟩),
  (.live ⟨8962, by decide⟩, .live ⟨8963, by decide⟩),
  (.live ⟨8964, by decide⟩, .live ⟨8965, by decide⟩),
  (.live ⟨8966, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.live ⟨8967, by decide⟩, .live ⟨8968, by decide⟩),
  (.live ⟨8969, by decide⟩, .live ⟨8970, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨8971, by decide⟩),
  (.live ⟨8972, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨8973, by decide⟩, .live ⟨8974, by decide⟩),
  (.live ⟨8975, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,false,true]⟩ [true,false,false,true,true,true,false,true,false,true,true,false,false,true]),
  (.live ⟨8976, by decide⟩, .live ⟨8977, by decide⟩),
  (.live ⟨8978, by decide⟩, .live ⟨8979, by decide⟩),
  (.live ⟨8980, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,true,false]⟩ [true,false,false,true,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨8981, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8982, by decide⟩),
  (.live ⟨8983, by decide⟩, .live ⟨8984, by decide⟩),
  (.live ⟨8985, by decide⟩, .live ⟨8986, by decide⟩),
  (.live ⟨8987, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨8988, by decide⟩, .live ⟨8989, by decide⟩),
  (.live ⟨8990, by decide⟩, .live ⟨8991, by decide⟩),
  (.live ⟨8992, by decide⟩, .live ⟨8993, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8994, by decide⟩),
  (.live ⟨8995, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨8996, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨8997, by decide⟩, .live ⟨8998, by decide⟩),
  (.live ⟨8999, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨9000, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨9001, by decide⟩, .live ⟨9002, by decide⟩),
  (.live ⟨9003, by decide⟩, .live ⟨9004, by decide⟩),
  (.live ⟨9005, by decide⟩, .live ⟨9006, by decide⟩),
  (.live ⟨9007, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨9008, by decide⟩, .live ⟨9009, by decide⟩),
  (.live ⟨9010, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨9011, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨9012, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.live ⟨9013, by decide⟩, .live ⟨9014, by decide⟩),
  (.live ⟨9015, by decide⟩, .live ⟨9016, by decide⟩),
  (.live ⟨9017, by decide⟩, .live ⟨9018, by decide⟩),
  (.live ⟨9019, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨9020, by decide⟩, .live ⟨9021, by decide⟩),
  (.live ⟨9022, by decide⟩, .live ⟨9023, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨9024, by decide⟩),
  (.live ⟨9025, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨9026, by decide⟩, .live ⟨9027, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨9028, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨9029, by decide⟩),
  (.live ⟨9030, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨9031, by decide⟩, .live ⟨9032, by decide⟩),
  (.live ⟨9033, by decide⟩, .live ⟨9034, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,false], .live ⟨9035, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨9036, by decide⟩),
  (.live ⟨9037, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨9038, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨9039, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨9040, by decide⟩, .live ⟨9041, by decide⟩),
  (.live ⟨9042, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,false], .live ⟨9043, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨9044, by decide⟩),
  (.live ⟨9045, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨9046, by decide⟩),
  (.live ⟨9047, by decide⟩, .live ⟨9048, by decide⟩),
  (.live ⟨9049, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.live ⟨9050, by decide⟩, .live ⟨9051, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨9052, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨9053, by decide⟩, .live ⟨9054, by decide⟩),
  (.live ⟨9055, by decide⟩, .live ⟨9056, by decide⟩),
  (.live ⟨9057, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨9058, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨9059, by decide⟩, .live ⟨9060, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨9061, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨9062, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨9063, by decide⟩),
  (.live ⟨9064, by decide⟩, .live ⟨9065, by decide⟩),
  (.live ⟨9066, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨9067, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨9068, by decide⟩, .live ⟨9069, by decide⟩),
  (.live ⟨9070, by decide⟩, .live ⟨9071, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨9072, by decide⟩),
  (.live ⟨9073, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨9074, by decide⟩, .live ⟨9075, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨9076, by decide⟩),
  (.live ⟨9077, by decide⟩, .live ⟨9078, by decide⟩),
  (.live ⟨9079, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨9080, by decide⟩, .live ⟨9081, by decide⟩),
  (.live ⟨9082, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨9083, by decide⟩, .live ⟨9084, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨9085, by decide⟩),
  (.live ⟨9086, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨9087, by decide⟩, .live ⟨9088, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨9089, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 5755 < data.size then data[k - 5755]'h else (.missing, .missing)
def part0 : List ℕ := [5755, 5756, 5757, 5758, 5759, 5760, 5761, 5762, 5763, 5764, 5765, 5766, 5767, 5768, 5769, 5770]
def part1 : List ℕ := [5771, 5772, 5773, 5774, 5775, 5776, 5777, 5778, 5779, 5780, 5781, 5782, 5783, 5784, 5785, 5786]
def part2 : List ℕ := [5787, 5788, 5789, 5790, 5791, 5792, 5793, 5794, 5795, 5796, 5797, 5798, 5799, 5800, 5801, 5802]
def part3 : List ℕ := [5803, 5804, 5805, 5806, 5807, 5808, 5809, 5810, 5811, 5812, 5813, 5814, 5815, 5816, 5817, 5818]
def part4 : List ℕ := [5819, 5820, 5821, 5822, 5823, 5824, 5825, 5826, 5827, 5828, 5829, 5830, 5831, 5832, 5833, 5834]
def part5 : List ℕ := [5835, 5836, 5837, 5838, 5839, 5840, 5841, 5842, 5843, 5844, 5845, 5846, 5847, 5848, 5849, 5850]
def part6 : List ℕ := [5851, 5852, 5853, 5854, 5855, 5856, 5857, 5858, 5859, 5860, 5861, 5862, 5863, 5864, 5865, 5866]
def part7 : List ℕ := [5867, 5868, 5869, 5870, 5871, 5872, 5873, 5874, 5875, 5876, 5877, 5878, 5879, 5880, 5881, 5882]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 5755 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 5755 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 5755 5883 := isem_of_all desc 10263 5755 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_05755
