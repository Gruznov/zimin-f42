import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_06651`: parents 6651 … 6702

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 4 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 6651 6703` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_06651
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨10183, by decide⟩),
  (.live ⟨10184, by decide⟩, .live ⟨10185, by decide⟩),
  (.live ⟨10186, by decide⟩, .live ⟨10187, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨10188, by decide⟩),
  (.live ⟨10189, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨10190, by decide⟩, .live ⟨10191, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨10192, by decide⟩),
  (.live ⟨10193, by decide⟩, .live ⟨10194, by decide⟩),
  (.live ⟨10195, by decide⟩, .live ⟨10196, by decide⟩),
  (.live ⟨10197, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨10198, by decide⟩, .live ⟨10199, by decide⟩),
  (.live ⟨10200, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨10201, by decide⟩, .live ⟨10202, by decide⟩),
  (.live ⟨10203, by decide⟩, .live ⟨10204, by decide⟩),
  (.live ⟨10205, by decide⟩, .live ⟨10206, by decide⟩),
  (.live ⟨10207, by decide⟩, .live ⟨10208, by decide⟩),
  (.live ⟨10209, by decide⟩, .live ⟨10210, by decide⟩),
  (.live ⟨10211, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨10212, by decide⟩),
  (.live ⟨10213, by decide⟩, .live ⟨10214, by decide⟩),
  (.live ⟨10215, by decide⟩, .live ⟨10216, by decide⟩),
  (.live ⟨10217, by decide⟩, .live ⟨10218, by decide⟩),
  (.live ⟨10219, by decide⟩, .live ⟨10220, by decide⟩),
  (.live ⟨10221, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨10222, by decide⟩),
  (.live ⟨10223, by decide⟩, .live ⟨10224, by decide⟩),
  (.live ⟨10225, by decide⟩, .live ⟨10226, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨10227, by decide⟩),
  (.live ⟨10228, by decide⟩, .live ⟨10229, by decide⟩),
  (.live ⟨10230, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨10231, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨10232, by decide⟩),
  (.live ⟨10233, by decide⟩, .live ⟨10234, by decide⟩),
  (.live ⟨10235, by decide⟩, .live ⟨10236, by decide⟩),
  (.live ⟨10237, by decide⟩, .live ⟨10238, by decide⟩),
  (.live ⟨10239, by decide⟩, .live ⟨10240, by decide⟩),
  (.live ⟨10241, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨10242, by decide⟩, .live ⟨10243, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨10244, by decide⟩),
  (.live ⟨10245, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨10246, by decide⟩, .live ⟨10247, by decide⟩),
  (.live ⟨10248, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨10249, by decide⟩, .live ⟨10250, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨10251, by decide⟩),
  (.live ⟨10252, by decide⟩, .live ⟨10253, by decide⟩),
  (.live ⟨10254, by decide⟩, .live ⟨10255, by decide⟩),
  (.live ⟨10256, by decide⟩, .live ⟨10257, by decide⟩),
  (.live ⟨10258, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨10259, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨10260, by decide⟩, .live ⟨10261, by decide⟩),
  (.live ⟨10262, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 6651 < data.size then data[k - 6651]'h else (.missing, .missing)
def part0 : List ℕ := [6651, 6652, 6653, 6654, 6655, 6656, 6657, 6658, 6659, 6660, 6661, 6662, 6663, 6664, 6665, 6666]
def part1 : List ℕ := [6667, 6668, 6669, 6670, 6671, 6672, 6673, 6674, 6675, 6676, 6677, 6678, 6679, 6680, 6681, 6682]
def part2 : List ℕ := [6683, 6684, 6685, 6686, 6687, 6688, 6689, 6690, 6691, 6692, 6693, 6694, 6695, 6696, 6697, 6698]
def part3 : List ℕ := [6699, 6700, 6701, 6702]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3)))
theorem parts_exact : allParts = List.range' 6651 52 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 6651 52).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3)))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3)).mpr ⟨part2_checked, part3_checked⟩⟩⟩
theorem chunk_sem : ISem 10263 6651 6703 := isem_of_all desc 10263 6651 52 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_06651
