import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_09519`: parents 9519 … 9646

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 9519 9647` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_09519
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨14115, by decide⟩, .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨14116, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨14117, by decide⟩, .live ⟨14118, by decide⟩),
  (.live ⟨14119, by decide⟩, .live ⟨14120, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨14121, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨14122, by decide⟩),
  (.live ⟨14123, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨14124, by decide⟩),
  (.live ⟨14125, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨14126, by decide⟩, .live ⟨14127, by decide⟩),
  (.live ⟨14128, by decide⟩, .live ⟨14129, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨14130, by decide⟩),
  (.live ⟨14131, by decide⟩, .live ⟨14132, by decide⟩),
  (.live ⟨14133, by decide⟩, .live ⟨14134, by decide⟩),
  (.live ⟨14135, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨14136, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨14137, by decide⟩),
  (.live ⟨14138, by decide⟩, .live ⟨14139, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨14140, by decide⟩),
  (.live ⟨14141, by decide⟩, .live ⟨14142, by decide⟩),
  (.live ⟨14143, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.live ⟨14144, by decide⟩, .live ⟨14145, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨14146, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨14147, by decide⟩, .live ⟨14148, by decide⟩),
  (.live ⟨14149, by decide⟩, .live ⟨14150, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨14151, by decide⟩),
  (.live ⟨14152, by decide⟩, .live ⟨14153, by decide⟩),
  (.live ⟨14154, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨14155, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨14156, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨14157, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨14158, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨14159, by decide⟩),
  (.live ⟨14160, by decide⟩, .live ⟨14161, by decide⟩),
  (.live ⟨14162, by decide⟩, .live ⟨14163, by decide⟩),
  (.live ⟨14164, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨14165, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨14166, by decide⟩, .live ⟨14167, by decide⟩),
  (.live ⟨14168, by decide⟩, .live ⟨14169, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨14170, by decide⟩),
  (.live ⟨14171, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨14172, by decide⟩, .live ⟨14173, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨14174, by decide⟩),
  (.live ⟨14175, by decide⟩, .live ⟨14176, by decide⟩),
  (.live ⟨14177, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨14178, by decide⟩, .live ⟨14179, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨14180, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨14181, by decide⟩, .live ⟨14182, by decide⟩),
  (.live ⟨14183, by decide⟩, .live ⟨14184, by decide⟩),
  (.live ⟨14185, by decide⟩, .live ⟨14186, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,true,false], .live ⟨14187, by decide⟩),
  (.live ⟨14188, by decide⟩, .live ⟨14189, by decide⟩),
  (.live ⟨14190, by decide⟩, .live ⟨14191, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨14192, by decide⟩),
  (.live ⟨14193, by decide⟩, .live ⟨14194, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨14195, by decide⟩, .live ⟨14196, by decide⟩),
  (.live ⟨14197, by decide⟩, .live ⟨14198, by decide⟩),
  (.live ⟨14199, by decide⟩, .live ⟨14200, by decide⟩),
  (.live ⟨14201, by decide⟩, .live ⟨14202, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨14203, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .live ⟨14204, by decide⟩),
  (.live ⟨14205, by decide⟩, .live ⟨14206, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .live ⟨14207, by decide⟩),
  (.live ⟨14208, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨14209, by decide⟩, .live ⟨14210, by decide⟩),
  (.live ⟨14211, by decide⟩, .live ⟨14212, by decide⟩),
  (.live ⟨14213, by decide⟩, .live ⟨14214, by decide⟩),
  (.live ⟨14215, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨14216, by decide⟩, .live ⟨14217, by decide⟩),
  (.live ⟨14218, by decide⟩, .live ⟨14219, by decide⟩),
  (.live ⟨14220, by decide⟩, .live ⟨14221, by decide⟩),
  (.live ⟨14222, by decide⟩, .live ⟨14223, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨14224, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨14225, by decide⟩, .live ⟨14226, by decide⟩),
  (.live ⟨14227, by decide⟩, .live ⟨14228, by decide⟩),
  (.live ⟨14229, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨14230, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨14231, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .live ⟨14232, by decide⟩),
  (.live ⟨14233, by decide⟩, .live ⟨14234, by decide⟩),
  (.live ⟨14235, by decide⟩, .live ⟨14236, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨14237, by decide⟩),
  (.live ⟨14238, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨14239, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨14240, by decide⟩, .live ⟨14241, by decide⟩),
  (.live ⟨14242, by decide⟩, .live ⟨14243, by decide⟩),
  (.live ⟨14244, by decide⟩, .live ⟨14245, by decide⟩),
  (.live ⟨14246, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨14247, by decide⟩),
  (.live ⟨14248, by decide⟩, .live ⟨14249, by decide⟩),
  (.live ⟨14250, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨14251, by decide⟩, .live ⟨14252, by decide⟩),
  (.live ⟨14253, by decide⟩, .live ⟨14254, by decide⟩),
  (.live ⟨14255, by decide⟩, .live ⟨14256, by decide⟩),
  (.live ⟨14257, by decide⟩, .live ⟨14258, by decide⟩),
  (.live ⟨14259, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨14260, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨14261, by decide⟩, .live ⟨14262, by decide⟩),
  (.live ⟨14263, by decide⟩, .live ⟨14264, by decide⟩),
  (.live ⟨14265, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨14266, by decide⟩, .live ⟨14267, by decide⟩),
  (.live ⟨14268, by decide⟩, .live ⟨14269, by decide⟩),
  (.live ⟨14270, by decide⟩, .live ⟨14271, by decide⟩),
  (.live ⟨14272, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.live ⟨14273, by decide⟩, .live ⟨14274, by decide⟩),
  (.live ⟨14275, by decide⟩, .live ⟨14276, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨14277, by decide⟩),
  (.live ⟨14278, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨14279, by decide⟩, .live ⟨14280, by decide⟩),
  (.live ⟨14281, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,false,true]⟩ [true,false,false,true,true,true,false,true,false,true,true,false,false,true]),
  (.live ⟨14282, by decide⟩, .live ⟨14283, by decide⟩),
  (.live ⟨14284, by decide⟩, .live ⟨14285, by decide⟩),
  (.live ⟨14286, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,true,false]⟩ [true,false,false,true,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨14287, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨14288, by decide⟩),
  (.live ⟨14289, by decide⟩, .live ⟨14290, by decide⟩),
  (.live ⟨14291, by decide⟩, .live ⟨14292, by decide⟩),
  (.live ⟨14293, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨14294, by decide⟩, .live ⟨14295, by decide⟩),
  (.live ⟨14296, by decide⟩, .live ⟨14297, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 9519 < data.size then data[k - 9519]'h else (.missing, .missing)
def part0 : List ℕ := [9519, 9520, 9521, 9522, 9523, 9524, 9525, 9526, 9527, 9528, 9529, 9530, 9531, 9532, 9533, 9534]
def part1 : List ℕ := [9535, 9536, 9537, 9538, 9539, 9540, 9541, 9542, 9543, 9544, 9545, 9546, 9547, 9548, 9549, 9550]
def part2 : List ℕ := [9551, 9552, 9553, 9554, 9555, 9556, 9557, 9558, 9559, 9560, 9561, 9562, 9563, 9564, 9565, 9566]
def part3 : List ℕ := [9567, 9568, 9569, 9570, 9571, 9572, 9573, 9574, 9575, 9576, 9577, 9578, 9579, 9580, 9581, 9582]
def part4 : List ℕ := [9583, 9584, 9585, 9586, 9587, 9588, 9589, 9590, 9591, 9592, 9593, 9594, 9595, 9596, 9597, 9598]
def part5 : List ℕ := [9599, 9600, 9601, 9602, 9603, 9604, 9605, 9606, 9607, 9608, 9609, 9610, 9611, 9612, 9613, 9614]
def part6 : List ℕ := [9615, 9616, 9617, 9618, 9619, 9620, 9621, 9622, 9623, 9624, 9625, 9626, 9627, 9628, 9629, 9630]
def part7 : List ℕ := [9631, 9632, 9633, 9634, 9635, 9636, 9637, 9638, 9639, 9640, 9641, 9642, 9643, 9644, 9645, 9646]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 9519 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 9519 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 9519 9647 := isem_of_all desc 15115 9519 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_09519
