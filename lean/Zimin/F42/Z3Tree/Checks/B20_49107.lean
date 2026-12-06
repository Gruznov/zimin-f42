import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_49107`: parents 49107 … 49170

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 49107 49171` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_49107
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨57321, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨57322, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨57323, by decide⟩, .live ⟨57324, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨57325, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨57326, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨57327, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨57328, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨57329, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨57330, by decide⟩),
  (.live ⟨57331, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨57332, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨57333, by decide⟩, .live ⟨57334, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨57335, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨57336, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨57337, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨57338, by decide⟩),
  (.live ⟨57339, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨57340, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨57341, by decide⟩, .live ⟨57342, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨57343, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨57344, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨57345, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨57346, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨57347, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨57348, by decide⟩, .live ⟨57349, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨57350, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨57351, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨57352, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨57353, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨57354, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨57355, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨57356, by decide⟩),
  (.live ⟨57357, by decide⟩, .live ⟨57358, by decide⟩),
  (.live ⟨57359, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨57360, by decide⟩, .live ⟨57361, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨57362, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨57363, by decide⟩, .live ⟨57364, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨57365, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57366, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨57367, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨57368, by decide⟩, .live ⟨57369, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨57370, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨57371, by decide⟩, .live ⟨57372, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨57373, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨57374, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨57375, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨57376, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 49107) (.missing, .missing)
def part0 : List ℕ := [49107, 49108, 49109, 49110, 49111, 49112, 49113, 49114]
def part1 : List ℕ := [49115, 49116, 49117, 49118, 49119, 49120, 49121, 49122]
def part2 : List ℕ := [49123, 49124, 49125, 49126, 49127, 49128, 49129, 49130]
def part3 : List ℕ := [49131, 49132, 49133, 49134, 49135, 49136, 49137, 49138]
def part4 : List ℕ := [49139, 49140, 49141, 49142, 49143, 49144, 49145, 49146]
def part5 : List ℕ := [49147, 49148, 49149, 49150, 49151, 49152, 49153, 49154]
def part6 : List ℕ := [49155, 49156, 49157, 49158, 49159, 49160, 49161, 49162]
def part7 : List ℕ := [49163, 49164, 49165, 49166, 49167, 49168, 49169, 49170]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 49107 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 49107 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 49107 49171 := isem_of_all desc 62275 49107 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_49107
