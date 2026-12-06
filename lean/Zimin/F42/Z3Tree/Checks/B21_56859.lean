import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B21_56859`: parents 56859 … 56922

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 68187
(`brOkD desc 68187`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 68187 56859 56923` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B21_56859
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨63915, by decide⟩, .live ⟨63916, by decide⟩),
  (.live ⟨63917, by decide⟩, .live ⟨63918, by decide⟩),
  (.live ⟨63919, by decide⟩, .live ⟨63920, by decide⟩),
  (.live ⟨63921, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨63922, by decide⟩),
  (.live ⟨63923, by decide⟩, .live ⟨63924, by decide⟩),
  (.live ⟨63925, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨63926, by decide⟩, .live ⟨63927, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨63928, by decide⟩),
  (.live ⟨63929, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨63930, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨63931, by decide⟩),
  (.live ⟨63932, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨63933, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨63934, by decide⟩, .live ⟨63935, by decide⟩),
  (.live ⟨63936, by decide⟩, .live ⟨63937, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨63938, by decide⟩),
  (.live ⟨63939, by decide⟩, .live ⟨63940, by decide⟩),
  (.live ⟨63941, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨63942, by decide⟩),
  (.live ⟨63943, by decide⟩, .live ⟨63944, by decide⟩),
  (.live ⟨63945, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨63946, by decide⟩, .live ⟨63947, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨63948, by decide⟩),
  (.live ⟨63949, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨63950, by decide⟩, .live ⟨63951, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨63952, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨63953, by decide⟩),
  (.live ⟨63954, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨63955, by decide⟩),
  (.live ⟨63956, by decide⟩, .live ⟨63957, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨63958, by decide⟩),
  (.live ⟨63959, by decide⟩, .live ⟨63960, by decide⟩),
  (.live ⟨63961, by decide⟩, .live ⟨63962, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨63963, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨63964, by decide⟩),
  (.live ⟨63965, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨63966, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨63967, by decide⟩),
  (.live ⟨63968, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨63969, by decide⟩, .live ⟨63970, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨63971, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨63972, by decide⟩),
  (.live ⟨63973, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨63974, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false]⟩ [false,true,false,true,true,false,true,true,false,false,true,false], .live ⟨63975, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨63976, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨63977, by decide⟩, .live ⟨63978, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨63979, by decide⟩, .live ⟨63980, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 56859) (.missing, .missing)
def part0 : List ℕ := [56859, 56860, 56861, 56862, 56863, 56864, 56865, 56866]
def part1 : List ℕ := [56867, 56868, 56869, 56870, 56871, 56872, 56873, 56874]
def part2 : List ℕ := [56875, 56876, 56877, 56878, 56879, 56880, 56881, 56882]
def part3 : List ℕ := [56883, 56884, 56885, 56886, 56887, 56888, 56889, 56890]
def part4 : List ℕ := [56891, 56892, 56893, 56894, 56895, 56896, 56897, 56898]
def part5 : List ℕ := [56899, 56900, 56901, 56902, 56903, 56904, 56905, 56906]
def part6 : List ℕ := [56907, 56908, 56909, 56910, 56911, 56912, 56913, 56914]
def part7 : List ℕ := [56915, 56916, 56917, 56918, 56919, 56920, 56921, 56922]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 56859 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 68187) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 68187) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 68187) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 68187) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 68187) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 68187) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 68187) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 68187) = true := by decide +kernel
theorem chunk_checked : (List.range' 56859 64).all (brOkD desc 68187) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 68187) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 68187) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 68187) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 68187) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 68187) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 68187) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 68187) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 68187 56859 56923 := isem_of_all desc 68187 56859 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B21_56859
