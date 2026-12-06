import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_62171`: parents 62171 … 62234

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 62171 62235` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_62171
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨68107, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨68108, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨68109, by decide⟩, .live ⟨68110, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨68111, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨68112, by decide⟩),
  (.live ⟨68113, by decide⟩, .live ⟨68114, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨68115, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨68116, by decide⟩, .live ⟨68117, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,false], .live ⟨68118, by decide⟩),
  (.live ⟨68119, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨68120, by decide⟩, .live ⟨68121, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68122, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨68123, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨68124, by decide⟩, .live ⟨68125, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨68126, by decide⟩, .live ⟨68127, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨68128, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨68129, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68130, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨68131, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨68132, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68133, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨68134, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨68135, by decide⟩, .live ⟨68136, by decide⟩),
  (.live ⟨68137, by decide⟩, .live ⟨68138, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨68139, by decide⟩, .live ⟨68140, by decide⟩),
  (.live ⟨68141, by decide⟩, .live ⟨68142, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true]⟩ [false,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨68143, by decide⟩, .live ⟨68144, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨68145, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨68146, by decide⟩, .live ⟨68147, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨68148, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨68149, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨68150, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨68151, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨68152, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨68153, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨68154, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 62171) (.missing, .missing)
def part0 : List ℕ := [62171, 62172, 62173, 62174, 62175, 62176, 62177, 62178]
def part1 : List ℕ := [62179, 62180, 62181, 62182, 62183, 62184, 62185, 62186]
def part2 : List ℕ := [62187, 62188, 62189, 62190, 62191, 62192, 62193, 62194]
def part3 : List ℕ := [62195, 62196, 62197, 62198, 62199, 62200, 62201, 62202]
def part4 : List ℕ := [62203, 62204, 62205, 62206, 62207, 62208, 62209, 62210]
def part5 : List ℕ := [62211, 62212, 62213, 62214, 62215, 62216, 62217, 62218]
def part6 : List ℕ := [62219, 62220, 62221, 62222, 62223, 62224, 62225, 62226]
def part7 : List ℕ := [62227, 62228, 62229, 62230, 62231, 62232, 62233, 62234]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 62171 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 62171 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 62171 62235 := isem_of_all desc 68187 62171 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_62171
