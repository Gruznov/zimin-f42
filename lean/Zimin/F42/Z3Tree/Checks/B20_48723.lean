import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_48723`: parents 48723 … 48786

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 48723 48787` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_48723
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨56988, by decide⟩),
  (.live ⟨56989, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨56990, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨56991, by decide⟩),
  (.live ⟨56992, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨56993, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨56994, by decide⟩, .live ⟨56995, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨56996, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨56997, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨56998, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨56999, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨57000, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨57001, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨57002, by decide⟩),
  (.live ⟨57003, by decide⟩, .live ⟨57004, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨57005, by decide⟩),
  (.live ⟨57006, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨57007, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨57008, by decide⟩, .live ⟨57009, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨57010, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨57011, by decide⟩),
  (.live ⟨57012, by decide⟩, .live ⟨57013, by decide⟩),
  (.live ⟨57014, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨57015, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57016, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨57017, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨57018, by decide⟩, .live ⟨57019, by decide⟩),
  (.live ⟨57020, by decide⟩, .live ⟨57021, by decide⟩),
  (.live ⟨57022, by decide⟩, .live ⟨57023, by decide⟩),
  (.live ⟨57024, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨57025, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨57026, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨57027, by decide⟩, .live ⟨57028, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨57029, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨57030, by decide⟩),
  (.live ⟨57031, by decide⟩, .live ⟨57032, by decide⟩),
  (.live ⟨57033, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨57034, by decide⟩),
  (.live ⟨57035, by decide⟩, .live ⟨57036, by decide⟩),
  (.live ⟨57037, by decide⟩, .live ⟨57038, by decide⟩),
  (.live ⟨57039, by decide⟩, .live ⟨57040, by decide⟩),
  (.live ⟨57041, by decide⟩, .live ⟨57042, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨57043, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨57044, by decide⟩, .live ⟨57045, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨57046, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨57047, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨57048, by decide⟩, .live ⟨57049, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false], .live ⟨57050, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .live ⟨57051, by decide⟩),
  (.live ⟨57052, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨57053, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 48723) (.missing, .missing)
def part0 : List ℕ := [48723, 48724, 48725, 48726, 48727, 48728, 48729, 48730]
def part1 : List ℕ := [48731, 48732, 48733, 48734, 48735, 48736, 48737, 48738]
def part2 : List ℕ := [48739, 48740, 48741, 48742, 48743, 48744, 48745, 48746]
def part3 : List ℕ := [48747, 48748, 48749, 48750, 48751, 48752, 48753, 48754]
def part4 : List ℕ := [48755, 48756, 48757, 48758, 48759, 48760, 48761, 48762]
def part5 : List ℕ := [48763, 48764, 48765, 48766, 48767, 48768, 48769, 48770]
def part6 : List ℕ := [48771, 48772, 48773, 48774, 48775, 48776, 48777, 48778]
def part7 : List ℕ := [48779, 48780, 48781, 48782, 48783, 48784, 48785, 48786]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 48723 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 48723 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 48723 48787 := isem_of_all desc 62275 48723 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_48723
