import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_04475`: parents 4475 … 4602

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 4475 4603` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_04475
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,true,false,false,false], .live ⟨7057, by decide⟩),
  (.live ⟨7058, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨7059, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,true,true,false,false,false], .live ⟨7060, by decide⟩),
  (.live ⟨7061, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨7062, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,false,false,false], .live ⟨7063, by decide⟩),
  (.live ⟨7064, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨7065, by decide⟩, .live ⟨7066, by decide⟩),
  (.live ⟨7067, by decide⟩, .live ⟨7068, by decide⟩),
  (.live ⟨7069, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨7070, by decide⟩),
  (.live ⟨7071, by decide⟩, .live ⟨7072, by decide⟩),
  (.live ⟨7073, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨7074, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,false,false,false], .live ⟨7075, by decide⟩),
  (.live ⟨7076, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨7077, by decide⟩, .live ⟨7078, by decide⟩),
  (.live ⟨7079, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨7080, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨7081, by decide⟩),
  (.live ⟨7082, by decide⟩, .live ⟨7083, by decide⟩),
  (.live ⟨7084, by decide⟩, .live ⟨7085, by decide⟩),
  (.live ⟨7086, by decide⟩, .live ⟨7087, by decide⟩),
  (.live ⟨7088, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨7089, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .live ⟨7090, by decide⟩),
  (.live ⟨7091, by decide⟩, .live ⟨7092, by decide⟩),
  (.live ⟨7093, by decide⟩, .live ⟨7094, by decide⟩),
  (.live ⟨7095, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,false], .live ⟨7096, by decide⟩),
  (.live ⟨7097, by decide⟩, .live ⟨7098, by decide⟩),
  (.live ⟨7099, by decide⟩, .live ⟨7100, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨7101, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨7102, by decide⟩),
  (.live ⟨7103, by decide⟩, .live ⟨7104, by decide⟩),
  (.live ⟨7105, by decide⟩, .live ⟨7106, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨7107, by decide⟩),
  (.live ⟨7108, by decide⟩, .live ⟨7109, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨7110, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,false], .live ⟨7111, by decide⟩),
  (.live ⟨7112, by decide⟩, .live ⟨7113, by decide⟩),
  (.live ⟨7114, by decide⟩, .live ⟨7115, by decide⟩),
  (.live ⟨7116, by decide⟩, .live ⟨7117, by decide⟩),
  (.live ⟨7118, by decide⟩, .live ⟨7119, by decide⟩),
  (.live ⟨7120, by decide⟩, .live ⟨7121, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,false], .live ⟨7122, by decide⟩),
  (.live ⟨7123, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨7124, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,false], .live ⟨7125, by decide⟩),
  (.live ⟨7126, by decide⟩, .live ⟨7127, by decide⟩),
  (.live ⟨7128, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨7129, by decide⟩, .live ⟨7130, by decide⟩),
  (.live ⟨7131, by decide⟩, .live ⟨7132, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨7133, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨7134, by decide⟩),
  (.live ⟨7135, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨7136, by decide⟩, .live ⟨7137, by decide⟩),
  (.live ⟨7138, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨7139, by decide⟩, .live ⟨7140, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,false], .live ⟨7141, by decide⟩),
  (.live ⟨7142, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨7143, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,false], .live ⟨7144, by decide⟩),
  (.live ⟨7145, by decide⟩, .live ⟨7146, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨7147, by decide⟩),
  (.live ⟨7148, by decide⟩, .live ⟨7149, by decide⟩),
  (.live ⟨7150, by decide⟩, .live ⟨7151, by decide⟩),
  (.live ⟨7152, by decide⟩, .live ⟨7153, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,false], .live ⟨7154, by decide⟩),
  (.live ⟨7155, by decide⟩, .live ⟨7156, by decide⟩),
  (.live ⟨7157, by decide⟩, .live ⟨7158, by decide⟩),
  (.live ⟨7159, by decide⟩, .live ⟨7160, by decide⟩),
  (.live ⟨7161, by decide⟩, .live ⟨7162, by decide⟩),
  (.live ⟨7163, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨7164, by decide⟩),
  (.live ⟨7165, by decide⟩, .live ⟨7166, by decide⟩),
  (.live ⟨7167, by decide⟩, .live ⟨7168, by decide⟩),
  (.live ⟨7169, by decide⟩, .live ⟨7170, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨7171, by decide⟩),
  (.live ⟨7172, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨7173, by decide⟩, .live ⟨7174, by decide⟩),
  (.live ⟨7175, by decide⟩, .live ⟨7176, by decide⟩),
  (.live ⟨7177, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨7178, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨7179, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨7180, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨7181, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨7182, by decide⟩),
  (.live ⟨7183, by decide⟩, .live ⟨7184, by decide⟩),
  (.live ⟨7185, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,false,true,false], .live ⟨7186, by decide⟩),
  (.live ⟨7187, by decide⟩, .live ⟨7188, by decide⟩),
  (.live ⟨7189, by decide⟩, .live ⟨7190, by decide⟩),
  (.live ⟨7191, by decide⟩, .live ⟨7192, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨7193, by decide⟩),
  (.live ⟨7194, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨7195, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨7196, by decide⟩, .live ⟨7197, by decide⟩),
  (.live ⟨7198, by decide⟩, .live ⟨7199, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨7200, by decide⟩),
  (.live ⟨7201, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨7202, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,false], .live ⟨7203, by decide⟩),
  (.live ⟨7204, by decide⟩, .live ⟨7205, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨7206, by decide⟩),
  (.live ⟨7207, by decide⟩, .live ⟨7208, by decide⟩),
  (.live ⟨7209, by decide⟩, .live ⟨7210, by decide⟩),
  (.live ⟨7211, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨7212, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨7213, by decide⟩),
  (.live ⟨7214, by decide⟩, .live ⟨7215, by decide⟩),
  (.live ⟨7216, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨7217, by decide⟩, .live ⟨7218, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨7219, by decide⟩),
  (.live ⟨7220, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨7221, by decide⟩, .live ⟨7222, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨7223, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨7224, by decide⟩),
  (.live ⟨7225, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨7226, by decide⟩, .live ⟨7227, by decide⟩),
  (.live ⟨7228, by decide⟩, .live ⟨7229, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨7230, by decide⟩),
  (.live ⟨7231, by decide⟩, .live ⟨7232, by decide⟩),
  (.live ⟨7233, by decide⟩, .live ⟨7234, by decide⟩),
  (.live ⟨7235, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨7236, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 4475 < data.size then data[k - 4475]'h else (.missing, .missing)
def part0 : List ℕ := [4475, 4476, 4477, 4478, 4479, 4480, 4481, 4482, 4483, 4484, 4485, 4486, 4487, 4488, 4489, 4490]
def part1 : List ℕ := [4491, 4492, 4493, 4494, 4495, 4496, 4497, 4498, 4499, 4500, 4501, 4502, 4503, 4504, 4505, 4506]
def part2 : List ℕ := [4507, 4508, 4509, 4510, 4511, 4512, 4513, 4514, 4515, 4516, 4517, 4518, 4519, 4520, 4521, 4522]
def part3 : List ℕ := [4523, 4524, 4525, 4526, 4527, 4528, 4529, 4530, 4531, 4532, 4533, 4534, 4535, 4536, 4537, 4538]
def part4 : List ℕ := [4539, 4540, 4541, 4542, 4543, 4544, 4545, 4546, 4547, 4548, 4549, 4550, 4551, 4552, 4553, 4554]
def part5 : List ℕ := [4555, 4556, 4557, 4558, 4559, 4560, 4561, 4562, 4563, 4564, 4565, 4566, 4567, 4568, 4569, 4570]
def part6 : List ℕ := [4571, 4572, 4573, 4574, 4575, 4576, 4577, 4578, 4579, 4580, 4581, 4582, 4583, 4584, 4585, 4586]
def part7 : List ℕ := [4587, 4588, 4589, 4590, 4591, 4592, 4593, 4594, 4595, 4596, 4597, 4598, 4599, 4600, 4601, 4602]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 4475 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 4475 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 4475 4603 := isem_of_all desc 10263 4475 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_04475
