import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_60763`: parents 60763 … 60826

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 60763 60827` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_60763
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨66984, by decide⟩),
  (.live ⟨66985, by decide⟩, .live ⟨66986, by decide⟩),
  (.live ⟨66987, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨66988, by decide⟩),
  (.live ⟨66989, by decide⟩, .live ⟨66990, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨66991, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨66992, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨66993, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨66994, by decide⟩),
  (.live ⟨66995, by decide⟩, .live ⟨66996, by decide⟩),
  (.live ⟨66997, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨66998, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨66999, by decide⟩, .live ⟨67000, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨67001, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨67002, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨67003, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨67004, by decide⟩),
  (.live ⟨67005, by decide⟩, .live ⟨67006, by decide⟩),
  (.live ⟨67007, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨67008, by decide⟩, .live ⟨67009, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨67010, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨67011, by decide⟩, .live ⟨67012, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨67013, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨67014, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨67015, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨67016, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨67017, by decide⟩),
  (.live ⟨67018, by decide⟩, .live ⟨67019, by decide⟩),
  (.live ⟨67020, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨67021, by decide⟩, .live ⟨67022, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨67023, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨67024, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨67025, by decide⟩, .live ⟨67026, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨67027, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨67028, by decide⟩, .live ⟨67029, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨67030, by decide⟩),
  (.live ⟨67031, by decide⟩, .live ⟨67032, by decide⟩),
  (.live ⟨67033, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨67034, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨67035, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨67036, by decide⟩),
  (.live ⟨67037, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨67038, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨67039, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨67040, by decide⟩),
  (.live ⟨67041, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨67042, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨67043, by decide⟩),
  (.live ⟨67044, by decide⟩, .live ⟨67045, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 60763) (.missing, .missing)
def part0 : List ℕ := [60763, 60764, 60765, 60766, 60767, 60768, 60769, 60770]
def part1 : List ℕ := [60771, 60772, 60773, 60774, 60775, 60776, 60777, 60778]
def part2 : List ℕ := [60779, 60780, 60781, 60782, 60783, 60784, 60785, 60786]
def part3 : List ℕ := [60787, 60788, 60789, 60790, 60791, 60792, 60793, 60794]
def part4 : List ℕ := [60795, 60796, 60797, 60798, 60799, 60800, 60801, 60802]
def part5 : List ℕ := [60803, 60804, 60805, 60806, 60807, 60808, 60809, 60810]
def part6 : List ℕ := [60811, 60812, 60813, 60814, 60815, 60816, 60817, 60818]
def part7 : List ℕ := [60819, 60820, 60821, 60822, 60823, 60824, 60825, 60826]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 60763 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 60763 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 60763 60827 := isem_of_all desc 68187 60763 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_60763
