import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_05115`: parents 5115 … 5242

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 5115 5243` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_05115
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨7981, by decide⟩, .live ⟨7982, by decide⟩),
  (.live ⟨7983, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨7984, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true]⟩ [false,true,true,false,false,false,true,false,false,true,false,true,true,false], .live ⟨7985, by decide⟩),
  (.live ⟨7986, by decide⟩, .live ⟨7987, by decide⟩),
  (.live ⟨7988, by decide⟩, .live ⟨7989, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true,false]⟩ [false,true,true,false,false,false,true,false,true,false,false,true,true,false], .live ⟨7990, by decide⟩),
  (.live ⟨7991, by decide⟩, .live ⟨7992, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨7993, by decide⟩),
  (.live ⟨7994, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨7995, by decide⟩, .live ⟨7996, by decide⟩),
  (.live ⟨7997, by decide⟩, .live ⟨7998, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨7999, by decide⟩),
  (.live ⟨8000, by decide⟩, .live ⟨8001, by decide⟩),
  (.live ⟨8002, by decide⟩, .live ⟨8003, by decide⟩),
  (.live ⟨8004, by decide⟩, .live ⟨8005, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨8006, by decide⟩),
  (.live ⟨8007, by decide⟩, .live ⟨8008, by decide⟩),
  (.live ⟨8009, by decide⟩, .live ⟨8010, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨8011, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨8012, by decide⟩),
  (.live ⟨8013, by decide⟩, .live ⟨8014, by decide⟩),
  (.live ⟨8015, by decide⟩, .live ⟨8016, by decide⟩),
  (.live ⟨8017, by decide⟩, .live ⟨8018, by decide⟩),
  (.live ⟨8019, by decide⟩, .live ⟨8020, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8021, by decide⟩),
  (.live ⟨8022, by decide⟩, .live ⟨8023, by decide⟩),
  (.live ⟨8024, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨8025, by decide⟩),
  (.live ⟨8026, by decide⟩, .live ⟨8027, by decide⟩),
  (.live ⟨8028, by decide⟩, .live ⟨8029, by decide⟩),
  (.live ⟨8030, by decide⟩, .live ⟨8031, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨8032, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,true,true,false], .live ⟨8033, by decide⟩),
  (.live ⟨8034, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8035, by decide⟩, .live ⟨8036, by decide⟩),
  (.live ⟨8037, by decide⟩, .live ⟨8038, by decide⟩),
  (.live ⟨8039, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨8040, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨8041, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8042, by decide⟩),
  (.live ⟨8043, by decide⟩, .live ⟨8044, by decide⟩),
  (.live ⟨8045, by decide⟩, .live ⟨8046, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨8047, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨8048, by decide⟩, .live ⟨8049, by decide⟩),
  (.live ⟨8050, by decide⟩, .live ⟨8051, by decide⟩),
  (.live ⟨8052, by decide⟩, .live ⟨8053, by decide⟩),
  (.live ⟨8054, by decide⟩, .live ⟨8055, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨8056, by decide⟩),
  (.live ⟨8057, by decide⟩, .live ⟨8058, by decide⟩),
  (.live ⟨8059, by decide⟩, .live ⟨8060, by decide⟩),
  (.live ⟨8061, by decide⟩, .live ⟨8062, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8063, by decide⟩),
  (.live ⟨8064, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨8065, by decide⟩, .live ⟨8066, by decide⟩),
  (.live ⟨8067, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨8068, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨8069, by decide⟩, .live ⟨8070, by decide⟩),
  (.live ⟨8071, by decide⟩, .live ⟨8072, by decide⟩),
  (.live ⟨8073, by decide⟩, .live ⟨8074, by decide⟩),
  (.live ⟨8075, by decide⟩, .live ⟨8076, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨8077, by decide⟩, .live ⟨8078, by decide⟩),
  (.live ⟨8079, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨8080, by decide⟩, .live ⟨8081, by decide⟩),
  (.live ⟨8082, by decide⟩, .live ⟨8083, by decide⟩),
  (.live ⟨8084, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨8085, by decide⟩, .live ⟨8086, by decide⟩),
  (.live ⟨8087, by decide⟩, .live ⟨8088, by decide⟩),
  (.live ⟨8089, by decide⟩, .live ⟨8090, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨8091, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨8092, by decide⟩, .live ⟨8093, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨8094, by decide⟩),
  (.live ⟨8095, by decide⟩, .live ⟨8096, by decide⟩),
  (.live ⟨8097, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨8098, by decide⟩, .live ⟨8099, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨8100, by decide⟩),
  (.live ⟨8101, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨8102, by decide⟩, .live ⟨8103, by decide⟩),
  (.live ⟨8104, by decide⟩, .live ⟨8105, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨8106, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,true,true,false], .live ⟨8107, by decide⟩),
  (.live ⟨8108, by decide⟩, .live ⟨8109, by decide⟩),
  (.live ⟨8110, by decide⟩, .live ⟨8111, by decide⟩),
  (.live ⟨8112, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨8113, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨8114, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8115, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨8116, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,true,true,false], .live ⟨8117, by decide⟩),
  (.live ⟨8118, by decide⟩, .live ⟨8119, by decide⟩),
  (.live ⟨8120, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨8121, by decide⟩, .live ⟨8122, by decide⟩),
  (.live ⟨8123, by decide⟩, .live ⟨8124, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨8125, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,false]⟩ [false,true,true,false,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨8126, by decide⟩, .live ⟨8127, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨8128, by decide⟩),
  (.live ⟨8129, by decide⟩, .live ⟨8130, by decide⟩),
  (.live ⟨8131, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨8132, by decide⟩, .live ⟨8133, by decide⟩),
  (.live ⟨8134, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨8135, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨8136, by decide⟩),
  (.live ⟨8137, by decide⟩, .live ⟨8138, by decide⟩),
  (.live ⟨8139, by decide⟩, .live ⟨8140, by decide⟩),
  (.live ⟨8141, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨8142, by decide⟩, .live ⟨8143, by decide⟩),
  (.live ⟨8144, by decide⟩, .live ⟨8145, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8146, by decide⟩),
  (.live ⟨8147, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨8148, by decide⟩),
  (.live ⟨8149, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨8150, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨8151, by decide⟩, .live ⟨8152, by decide⟩),
  (.live ⟨8153, by decide⟩, .live ⟨8154, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨8155, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .live ⟨8156, by decide⟩),
  (.live ⟨8157, by decide⟩, .live ⟨8158, by decide⟩),
  (.live ⟨8159, by decide⟩, .live ⟨8160, by decide⟩),
  (.live ⟨8161, by decide⟩, .live ⟨8162, by decide⟩),
  (.live ⟨8163, by decide⟩, .live ⟨8164, by decide⟩),
  (.live ⟨8165, by decide⟩, .live ⟨8166, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 5115 < data.size then data[k - 5115]'h else (.missing, .missing)
def part0 : List ℕ := [5115, 5116, 5117, 5118, 5119, 5120, 5121, 5122, 5123, 5124, 5125, 5126, 5127, 5128, 5129, 5130]
def part1 : List ℕ := [5131, 5132, 5133, 5134, 5135, 5136, 5137, 5138, 5139, 5140, 5141, 5142, 5143, 5144, 5145, 5146]
def part2 : List ℕ := [5147, 5148, 5149, 5150, 5151, 5152, 5153, 5154, 5155, 5156, 5157, 5158, 5159, 5160, 5161, 5162]
def part3 : List ℕ := [5163, 5164, 5165, 5166, 5167, 5168, 5169, 5170, 5171, 5172, 5173, 5174, 5175, 5176, 5177, 5178]
def part4 : List ℕ := [5179, 5180, 5181, 5182, 5183, 5184, 5185, 5186, 5187, 5188, 5189, 5190, 5191, 5192, 5193, 5194]
def part5 : List ℕ := [5195, 5196, 5197, 5198, 5199, 5200, 5201, 5202, 5203, 5204, 5205, 5206, 5207, 5208, 5209, 5210]
def part6 : List ℕ := [5211, 5212, 5213, 5214, 5215, 5216, 5217, 5218, 5219, 5220, 5221, 5222, 5223, 5224, 5225, 5226]
def part7 : List ℕ := [5227, 5228, 5229, 5230, 5231, 5232, 5233, 5234, 5235, 5236, 5237, 5238, 5239, 5240, 5241, 5242]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 5115 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 5115 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 5115 5243 := isem_of_all desc 10263 5115 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_05115
