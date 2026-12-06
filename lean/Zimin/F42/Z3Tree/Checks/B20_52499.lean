import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_52499`: parents 52499 … 52562

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 52499 52563` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_52499
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨60234, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨60235, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨60236, by decide⟩),
  (.live ⟨60237, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨60238, by decide⟩, .live ⟨60239, by decide⟩),
  (.live ⟨60240, by decide⟩, .live ⟨60241, by decide⟩),
  (.live ⟨60242, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨60243, by decide⟩),
  (.live ⟨60244, by decide⟩, .live ⟨60245, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨60246, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨60247, by decide⟩, .live ⟨60248, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨60249, by decide⟩, .live ⟨60250, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,true,false], .live ⟨60251, by decide⟩),
  (.live ⟨60252, by decide⟩, .live ⟨60253, by decide⟩),
  (.live ⟨60254, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨60255, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨60256, by decide⟩, .live ⟨60257, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨60258, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨60259, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨60260, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨60261, by decide⟩),
  (.live ⟨60262, by decide⟩, .live ⟨60263, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨60264, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨60265, by decide⟩, .live ⟨60266, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨60267, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨60268, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨60269, by decide⟩, .live ⟨60270, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,true,true,false,false,false], .live ⟨60271, by decide⟩),
  (.live ⟨60272, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨60273, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨60274, by decide⟩),
  (.live ⟨60275, by decide⟩, .live ⟨60276, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨60277, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨60278, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨60279, by decide⟩, .live ⟨60280, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,true,false], .live ⟨60281, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,false], .live ⟨60282, by decide⟩),
  (.live ⟨60283, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨60284, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨60285, by decide⟩),
  (.live ⟨60286, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨60287, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨60288, by decide⟩, .live ⟨60289, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨60290, by decide⟩),
  (.live ⟨60291, by decide⟩, .live ⟨60292, by decide⟩),
  (.live ⟨60293, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨60294, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨60295, by decide⟩, .live ⟨60296, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 52499) (.missing, .missing)
def part0 : List ℕ := [52499, 52500, 52501, 52502, 52503, 52504, 52505, 52506]
def part1 : List ℕ := [52507, 52508, 52509, 52510, 52511, 52512, 52513, 52514]
def part2 : List ℕ := [52515, 52516, 52517, 52518, 52519, 52520, 52521, 52522]
def part3 : List ℕ := [52523, 52524, 52525, 52526, 52527, 52528, 52529, 52530]
def part4 : List ℕ := [52531, 52532, 52533, 52534, 52535, 52536, 52537, 52538]
def part5 : List ℕ := [52539, 52540, 52541, 52542, 52543, 52544, 52545, 52546]
def part6 : List ℕ := [52547, 52548, 52549, 52550, 52551, 52552, 52553, 52554]
def part7 : List ℕ := [52555, 52556, 52557, 52558, 52559, 52560, 52561, 52562]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 52499 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 52499 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 52499 52563 := isem_of_all desc 62275 52499 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_52499
