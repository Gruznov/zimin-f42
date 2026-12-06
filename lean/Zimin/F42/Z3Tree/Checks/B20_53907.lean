import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_53907`: parents 53907 … 53970

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 53907 53971` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_53907
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨61517, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨61518, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨61519, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨61520, by decide⟩, .live ⟨61521, by decide⟩),
  (.live ⟨61522, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨61523, by decide⟩, .live ⟨61524, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨61525, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨61526, by decide⟩, .live ⟨61527, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨61528, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨61529, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨61530, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61531, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨61532, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨61533, by decide⟩, .live ⟨61534, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨61535, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨61536, by decide⟩, .live ⟨61537, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨61538, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨61539, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨61540, by decide⟩, .live ⟨61541, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨61542, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨61543, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨61544, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨61545, by decide⟩),
  (.live ⟨61546, by decide⟩, .live ⟨61547, by decide⟩),
  (.live ⟨61548, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨61549, by decide⟩, .live ⟨61550, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨61551, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨61552, by decide⟩, .live ⟨61553, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨61554, by decide⟩),
  (.live ⟨61555, by decide⟩, .live ⟨61556, by decide⟩),
  (.live ⟨61557, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨61558, by decide⟩, .live ⟨61559, by decide⟩),
  (.live ⟨61560, by decide⟩, .live ⟨61561, by decide⟩),
  (.live ⟨61562, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨61563, by decide⟩, .live ⟨61564, by decide⟩),
  (.live ⟨61565, by decide⟩, .live ⟨61566, by decide⟩),
  (.live ⟨61567, by decide⟩, .live ⟨61568, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨61569, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨61570, by decide⟩, .live ⟨61571, by decide⟩),
  (.live ⟨61572, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨61573, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨61574, by decide⟩),
  (.live ⟨61575, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 53907) (.missing, .missing)
def part0 : List ℕ := [53907, 53908, 53909, 53910, 53911, 53912, 53913, 53914]
def part1 : List ℕ := [53915, 53916, 53917, 53918, 53919, 53920, 53921, 53922]
def part2 : List ℕ := [53923, 53924, 53925, 53926, 53927, 53928, 53929, 53930]
def part3 : List ℕ := [53931, 53932, 53933, 53934, 53935, 53936, 53937, 53938]
def part4 : List ℕ := [53939, 53940, 53941, 53942, 53943, 53944, 53945, 53946]
def part5 : List ℕ := [53947, 53948, 53949, 53950, 53951, 53952, 53953, 53954]
def part6 : List ℕ := [53955, 53956, 53957, 53958, 53959, 53960, 53961, 53962]
def part7 : List ℕ := [53963, 53964, 53965, 53966, 53967, 53968, 53969, 53970]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 53907 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 53907 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 53907 53971 := isem_of_all desc 62275 53907 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_53907
