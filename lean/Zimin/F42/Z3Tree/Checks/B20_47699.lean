import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_47699`: parents 47699 … 47762

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 47699 47763` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_47699
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨56015, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨56016, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,false,false,true,true,false], .live ⟨56017, by decide⟩),
  (.live ⟨56018, by decide⟩, .live ⟨56019, by decide⟩),
  (.live ⟨56020, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨56021, by decide⟩, .live ⟨56022, by decide⟩),
  (.live ⟨56023, by decide⟩, .live ⟨56024, by decide⟩),
  (.live ⟨56025, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨56026, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨56027, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨56028, by decide⟩, .live ⟨56029, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨56030, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨56031, by decide⟩, .live ⟨56032, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨56033, by decide⟩),
  (.live ⟨56034, by decide⟩, .live ⟨56035, by decide⟩),
  (.live ⟨56036, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨56037, by decide⟩, .live ⟨56038, by decide⟩),
  (.live ⟨56039, by decide⟩, .live ⟨56040, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨56041, by decide⟩, .live ⟨56042, by decide⟩),
  (.live ⟨56043, by decide⟩, .live ⟨56044, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨56045, by decide⟩, .live ⟨56046, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨56047, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨56048, by decide⟩, .live ⟨56049, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨56050, by decide⟩),
  (.live ⟨56051, by decide⟩, .live ⟨56052, by decide⟩),
  (.live ⟨56053, by decide⟩, .live ⟨56054, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨56055, by decide⟩, .live ⟨56056, by decide⟩),
  (.live ⟨56057, by decide⟩, .live ⟨56058, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨56059, by decide⟩),
  (.live ⟨56060, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨56061, by decide⟩, .live ⟨56062, by decide⟩),
  (.live ⟨56063, by decide⟩, .live ⟨56064, by decide⟩),
  (.live ⟨56065, by decide⟩, .live ⟨56066, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨56067, by decide⟩, .live ⟨56068, by decide⟩),
  (.live ⟨56069, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨56070, by decide⟩, .live ⟨56071, by decide⟩),
  (.live ⟨56072, by decide⟩, .live ⟨56073, by decide⟩),
  (.live ⟨56074, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨56075, by decide⟩, .live ⟨56076, by decide⟩),
  (.live ⟨56077, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨56078, by decide⟩, .live ⟨56079, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨56080, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨56081, by decide⟩, .live ⟨56082, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨56083, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨56084, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨56085, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨56086, by decide⟩),
  (.live ⟨56087, by decide⟩, .live ⟨56088, by decide⟩),
  (.live ⟨56089, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨56090, by decide⟩, .live ⟨56091, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨56092, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 47699) (.missing, .missing)
def part0 : List ℕ := [47699, 47700, 47701, 47702, 47703, 47704, 47705, 47706]
def part1 : List ℕ := [47707, 47708, 47709, 47710, 47711, 47712, 47713, 47714]
def part2 : List ℕ := [47715, 47716, 47717, 47718, 47719, 47720, 47721, 47722]
def part3 : List ℕ := [47723, 47724, 47725, 47726, 47727, 47728, 47729, 47730]
def part4 : List ℕ := [47731, 47732, 47733, 47734, 47735, 47736, 47737, 47738]
def part5 : List ℕ := [47739, 47740, 47741, 47742, 47743, 47744, 47745, 47746]
def part6 : List ℕ := [47747, 47748, 47749, 47750, 47751, 47752, 47753, 47754]
def part7 : List ℕ := [47755, 47756, 47757, 47758, 47759, 47760, 47761, 47762]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 47699 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 47699 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 47699 47763 := isem_of_all desc 62275 47699 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_47699
