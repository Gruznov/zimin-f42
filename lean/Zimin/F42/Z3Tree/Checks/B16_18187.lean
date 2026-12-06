import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_18187`: parents 18187 … 18314

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 18187 18315` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_18187
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨25062, by decide⟩, .live ⟨25063, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨25064, by decide⟩),
  (.live ⟨25065, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨25066, by decide⟩, .live ⟨25067, by decide⟩),
  (.live ⟨25068, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨25069, by decide⟩, .live ⟨25070, by decide⟩),
  (.live ⟨25071, by decide⟩, .live ⟨25072, by decide⟩),
  (.live ⟨25073, by decide⟩, .live ⟨25074, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨25075, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨25076, by decide⟩, .live ⟨25077, by decide⟩),
  (.live ⟨25078, by decide⟩, .live ⟨25079, by decide⟩),
  (.live ⟨25080, by decide⟩, .live ⟨25081, by decide⟩),
  (.live ⟨25082, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨25083, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨25084, by decide⟩, .live ⟨25085, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨25086, by decide⟩),
  (.live ⟨25087, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨25088, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨25089, by decide⟩),
  (.live ⟨25090, by decide⟩, .live ⟨25091, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨25092, by decide⟩),
  (.live ⟨25093, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨25094, by decide⟩, .live ⟨25095, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨25096, by decide⟩),
  (.live ⟨25097, by decide⟩, .live ⟨25098, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨25099, by decide⟩),
  (.live ⟨25100, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨25101, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨25102, by decide⟩, .live ⟨25103, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨25104, by decide⟩),
  (.live ⟨25105, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨25106, by decide⟩),
  (.live ⟨25107, by decide⟩, .live ⟨25108, by decide⟩),
  (.live ⟨25109, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨25110, by decide⟩),
  (.live ⟨25111, by decide⟩, .live ⟨25112, by decide⟩),
  (.live ⟨25113, by decide⟩, .live ⟨25114, by decide⟩),
  (.live ⟨25115, by decide⟩, .live ⟨25116, by decide⟩),
  (.live ⟨25117, by decide⟩, .live ⟨25118, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨25119, by decide⟩),
  (.live ⟨25120, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨25121, by decide⟩, .live ⟨25122, by decide⟩),
  (.live ⟨25123, by decide⟩, .live ⟨25124, by decide⟩),
  (.live ⟨25125, by decide⟩, .live ⟨25126, by decide⟩),
  (.live ⟨25127, by decide⟩, .live ⟨25128, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨25129, by decide⟩),
  (.live ⟨25130, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨25131, by decide⟩, .live ⟨25132, by decide⟩),
  (.live ⟨25133, by decide⟩, .live ⟨25134, by decide⟩),
  (.live ⟨25135, by decide⟩, .live ⟨25136, by decide⟩),
  (.live ⟨25137, by decide⟩, .live ⟨25138, by decide⟩),
  (.live ⟨25139, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨25140, by decide⟩),
  (.live ⟨25141, by decide⟩, .live ⟨25142, by decide⟩),
  (.live ⟨25143, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨25144, by decide⟩),
  (.live ⟨25145, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨25146, by decide⟩, .live ⟨25147, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨25148, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .live ⟨25149, by decide⟩),
  (.live ⟨25150, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨25151, by decide⟩, .live ⟨25152, by decide⟩),
  (.live ⟨25153, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨25154, by decide⟩, .live ⟨25155, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨25156, by decide⟩),
  (.live ⟨25157, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨25158, by decide⟩, .live ⟨25159, by decide⟩),
  (.live ⟨25160, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨25161, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .live ⟨25162, by decide⟩),
  (.live ⟨25163, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨25164, by decide⟩, .live ⟨25165, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨25166, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨25167, by decide⟩),
  (.live ⟨25168, by decide⟩, .live ⟨25169, by decide⟩),
  (.live ⟨25170, by decide⟩, .live ⟨25171, by decide⟩),
  (.live ⟨25172, by decide⟩, .live ⟨25173, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨25174, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨25175, by decide⟩, .live ⟨25176, by decide⟩),
  (.live ⟨25177, by decide⟩, .live ⟨25178, by decide⟩),
  (.live ⟨25179, by decide⟩, .live ⟨25180, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨25181, by decide⟩),
  (.live ⟨25182, by decide⟩, .live ⟨25183, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨25184, by decide⟩),
  (.live ⟨25185, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨25186, by decide⟩, .live ⟨25187, by decide⟩),
  (.live ⟨25188, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨25189, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨25190, by decide⟩),
  (.live ⟨25191, by decide⟩, .live ⟨25192, by decide⟩),
  (.live ⟨25193, by decide⟩, .live ⟨25194, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨25195, by decide⟩),
  (.live ⟨25196, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨25197, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨25198, by decide⟩, .live ⟨25199, by decide⟩),
  (.live ⟨25200, by decide⟩, .live ⟨25201, by decide⟩),
  (.live ⟨25202, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨25203, by decide⟩),
  (.live ⟨25204, by decide⟩, .live ⟨25205, by decide⟩),
  (.live ⟨25206, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨25207, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .live ⟨25208, by decide⟩),
  (.live ⟨25209, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨25210, by decide⟩, .live ⟨25211, by decide⟩),
  (.live ⟨25212, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨25213, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨25214, by decide⟩),
  (.live ⟨25215, by decide⟩, .live ⟨25216, by decide⟩),
  (.live ⟨25217, by decide⟩, .live ⟨25218, by decide⟩),
  (.live ⟨25219, by decide⟩, .live ⟨25220, by decide⟩),
  (.live ⟨25221, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨25222, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨25223, by decide⟩),
  (.live ⟨25224, by decide⟩, .live ⟨25225, by decide⟩),
  (.live ⟨25226, by decide⟩, .live ⟨25227, by decide⟩),
  (.live ⟨25228, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .live ⟨25229, by decide⟩),
  (.live ⟨25230, by decide⟩, .live ⟨25231, by decide⟩),
  (.live ⟨25232, by decide⟩, .live ⟨25233, by decide⟩),
  (.live ⟨25234, by decide⟩, .live ⟨25235, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 18187) (.missing, .missing)
def part0 : List ℕ := [18187, 18188, 18189, 18190, 18191, 18192, 18193, 18194, 18195, 18196, 18197, 18198, 18199, 18200, 18201, 18202]
def part1 : List ℕ := [18203, 18204, 18205, 18206, 18207, 18208, 18209, 18210, 18211, 18212, 18213, 18214, 18215, 18216, 18217, 18218]
def part2 : List ℕ := [18219, 18220, 18221, 18222, 18223, 18224, 18225, 18226, 18227, 18228, 18229, 18230, 18231, 18232, 18233, 18234]
def part3 : List ℕ := [18235, 18236, 18237, 18238, 18239, 18240, 18241, 18242, 18243, 18244, 18245, 18246, 18247, 18248, 18249, 18250]
def part4 : List ℕ := [18251, 18252, 18253, 18254, 18255, 18256, 18257, 18258, 18259, 18260, 18261, 18262, 18263, 18264, 18265, 18266]
def part5 : List ℕ := [18267, 18268, 18269, 18270, 18271, 18272, 18273, 18274, 18275, 18276, 18277, 18278, 18279, 18280, 18281, 18282]
def part6 : List ℕ := [18283, 18284, 18285, 18286, 18287, 18288, 18289, 18290, 18291, 18292, 18293, 18294, 18295, 18296, 18297, 18298]
def part7 : List ℕ := [18299, 18300, 18301, 18302, 18303, 18304, 18305, 18306, 18307, 18308, 18309, 18310, 18311, 18312, 18313, 18314]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 18187 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 18187 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 18187 18315 := isem_of_all desc 28897 18187 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_18187
