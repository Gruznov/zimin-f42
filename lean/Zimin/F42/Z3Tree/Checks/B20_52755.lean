import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B20_52755`: parents 52755 … 52818

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 62275
(`brOkD desc 62275`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 62275 52755 52819` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B20_52755
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨60479, by decide⟩, .live ⟨60480, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨60481, by decide⟩, .live ⟨60482, by decide⟩),
  (.live ⟨60483, by decide⟩, .live ⟨60484, by decide⟩),
  (.live ⟨60485, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨60486, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨60487, by decide⟩, .live ⟨60488, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨60489, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨60490, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨60491, by decide⟩, .live ⟨60492, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨60493, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨60494, by decide⟩, .live ⟨60495, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨60496, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨60497, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨60498, by decide⟩),
  (.live ⟨60499, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨60500, by decide⟩, .live ⟨60501, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨60502, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .live ⟨60503, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨60504, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨60505, by decide⟩, .live ⟨60506, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,false,false], .live ⟨60507, by decide⟩),
  (.live ⟨60508, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨60509, by decide⟩, .live ⟨60510, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,true,false,false,false], .live ⟨60511, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨60512, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨60513, by decide⟩, .live ⟨60514, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨60515, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨60516, by decide⟩),
  (.live ⟨60517, by decide⟩, .live ⟨60518, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨60519, by decide⟩),
  (.live ⟨60520, by decide⟩, .live ⟨60521, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨60522, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨60523, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨60524, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨60525, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨60526, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨60527, by decide⟩),
  (.live ⟨60528, by decide⟩, .live ⟨60529, by decide⟩),
  (.live ⟨60530, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 52755) (.missing, .missing)
def part0 : List ℕ := [52755, 52756, 52757, 52758, 52759, 52760, 52761, 52762]
def part1 : List ℕ := [52763, 52764, 52765, 52766, 52767, 52768, 52769, 52770]
def part2 : List ℕ := [52771, 52772, 52773, 52774, 52775, 52776, 52777, 52778]
def part3 : List ℕ := [52779, 52780, 52781, 52782, 52783, 52784, 52785, 52786]
def part4 : List ℕ := [52787, 52788, 52789, 52790, 52791, 52792, 52793, 52794]
def part5 : List ℕ := [52795, 52796, 52797, 52798, 52799, 52800, 52801, 52802]
def part6 : List ℕ := [52803, 52804, 52805, 52806, 52807, 52808, 52809, 52810]
def part7 : List ℕ := [52811, 52812, 52813, 52814, 52815, 52816, 52817, 52818]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 52755 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 62275) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 62275) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 62275) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 62275) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 62275) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 62275) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 62275) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 62275) = true := by decide +kernel
theorem chunk_checked : (List.range' 52755 64).all (brOkD desc 62275) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 62275) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 62275) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 62275) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 62275) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 62275) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 62275) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 62275) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 62275 52755 52819 := isem_of_all desc 62275 52755 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B20_52755
