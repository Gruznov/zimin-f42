import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_57499`: parents 57499 … 57562

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 57499 57563` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_57499
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨64441, by decide⟩, .live ⟨64442, by decide⟩),
  (.live ⟨64443, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨64444, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨64445, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,true,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨64446, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false], .live ⟨64447, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨64448, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨64449, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨64450, by decide⟩, .live ⟨64451, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨64452, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨64453, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨64454, by decide⟩),
  (.live ⟨64455, by decide⟩, .live ⟨64456, by decide⟩),
  (.live ⟨64457, by decide⟩, .live ⟨64458, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨64459, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,true,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false], .live ⟨64460, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,false,true,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨64461, by decide⟩),
  (.live ⟨64462, by decide⟩, .live ⟨64463, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨64464, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨64465, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨64466, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨64467, by decide⟩, .live ⟨64468, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨64469, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨64470, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨64471, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨64472, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,true,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨64473, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨64474, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true,false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 57499) (.missing, .missing)
def part0 : List ℕ := [57499, 57500, 57501, 57502, 57503, 57504, 57505, 57506]
def part1 : List ℕ := [57507, 57508, 57509, 57510, 57511, 57512, 57513, 57514]
def part2 : List ℕ := [57515, 57516, 57517, 57518, 57519, 57520, 57521, 57522]
def part3 : List ℕ := [57523, 57524, 57525, 57526, 57527, 57528, 57529, 57530]
def part4 : List ℕ := [57531, 57532, 57533, 57534, 57535, 57536, 57537, 57538]
def part5 : List ℕ := [57539, 57540, 57541, 57542, 57543, 57544, 57545, 57546]
def part6 : List ℕ := [57547, 57548, 57549, 57550, 57551, 57552, 57553, 57554]
def part7 : List ℕ := [57555, 57556, 57557, 57558, 57559, 57560, 57561, 57562]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 57499 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 57499 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 57499 57563 := isem_of_all desc 68187 57499 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_57499
