import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B24_72615`: parents 72615 … 72646

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 76469
(`brOkD desc 76469`), in 8 explicit parts of at most 4 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 76469 72615 72647` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B24_72615
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨75149, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨75150, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨75151, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨75152, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨75153, by decide⟩, .live ⟨75154, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨75155, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨75156, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨75157, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨75158, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨75159, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨75160, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨75161, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨75162, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨75163, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨75164, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨75165, by decide⟩, .live ⟨75166, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 72615) (.missing, .missing)
def part0 : List ℕ := [72615, 72616, 72617, 72618]
def part1 : List ℕ := [72619, 72620, 72621, 72622]
def part2 : List ℕ := [72623, 72624, 72625, 72626]
def part3 : List ℕ := [72627, 72628, 72629, 72630]
def part4 : List ℕ := [72631, 72632, 72633, 72634]
def part5 : List ℕ := [72635, 72636, 72637, 72638]
def part6 : List ℕ := [72639, 72640, 72641, 72642]
def part7 : List ℕ := [72643, 72644, 72645, 72646]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 72615 32 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 76469) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 76469) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 76469) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 76469) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 76469) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 76469) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 76469) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 76469) = true := by decide +kernel
theorem chunk_checked : (List.range' 72615 32).all (brOkD desc 76469) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 76469) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 76469) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 76469) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 76469) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 76469) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 76469) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 76469) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 76469 72615 72647 := isem_of_all desc 76469 72615 32 chunk_checked
end Zimin.F42.Z3Tree.Checks.B24_72615
