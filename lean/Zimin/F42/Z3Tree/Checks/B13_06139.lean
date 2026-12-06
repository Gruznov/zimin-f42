import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_06139`: parents 6139 … 6266

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 6139 6267` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_06139
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨9464, by decide⟩, .live ⟨9465, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨9466, by decide⟩),
  (.live ⟨9467, by decide⟩, .live ⟨9468, by decide⟩),
  (.live ⟨9469, by decide⟩, .live ⟨9470, by decide⟩),
  (.live ⟨9471, by decide⟩, .live ⟨9472, by decide⟩),
  (.live ⟨9473, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨9474, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨9475, by decide⟩),
  (.live ⟨9476, by decide⟩, .live ⟨9477, by decide⟩),
  (.live ⟨9478, by decide⟩, .live ⟨9479, by decide⟩),
  (.live ⟨9480, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨9481, by decide⟩),
  (.live ⟨9482, by decide⟩, .live ⟨9483, by decide⟩),
  (.live ⟨9484, by decide⟩, .live ⟨9485, by decide⟩),
  (.live ⟨9486, by decide⟩, .live ⟨9487, by decide⟩),
  (.live ⟨9488, by decide⟩, .live ⟨9489, by decide⟩),
  (.live ⟨9490, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨9491, by decide⟩),
  (.live ⟨9492, by decide⟩, .live ⟨9493, by decide⟩),
  (.live ⟨9494, by decide⟩, .live ⟨9495, by decide⟩),
  (.live ⟨9496, by decide⟩, .live ⟨9497, by decide⟩),
  (.live ⟨9498, by decide⟩, .live ⟨9499, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨9500, by decide⟩),
  (.live ⟨9501, by decide⟩, .live ⟨9502, by decide⟩),
  (.live ⟨9503, by decide⟩, .live ⟨9504, by decide⟩),
  (.live ⟨9505, by decide⟩, .live ⟨9506, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,false], .live ⟨9507, by decide⟩),
  (.live ⟨9508, by decide⟩, .live ⟨9509, by decide⟩),
  (.live ⟨9510, by decide⟩, .live ⟨9511, by decide⟩),
  (.live ⟨9512, by decide⟩, .live ⟨9513, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨9514, by decide⟩),
  (.live ⟨9515, by decide⟩, .live ⟨9516, by decide⟩),
  (.live ⟨9517, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨9518, by decide⟩),
  (.live ⟨9519, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨9520, by decide⟩, .live ⟨9521, by decide⟩),
  (.live ⟨9522, by decide⟩, .live ⟨9523, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨9524, by decide⟩),
  (.live ⟨9525, by decide⟩, .live ⟨9526, by decide⟩),
  (.live ⟨9527, by decide⟩, .live ⟨9528, by decide⟩),
  (.live ⟨9529, by decide⟩, .live ⟨9530, by decide⟩),
  (.live ⟨9531, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨9532, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨9533, by decide⟩),
  (.live ⟨9534, by decide⟩, .live ⟨9535, by decide⟩),
  (.live ⟨9536, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨9537, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨9538, by decide⟩),
  (.live ⟨9539, by decide⟩, .live ⟨9540, by decide⟩),
  (.live ⟨9541, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨9542, by decide⟩, .live ⟨9543, by decide⟩),
  (.live ⟨9544, by decide⟩, .live ⟨9545, by decide⟩),
  (.live ⟨9546, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨9547, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨9548, by decide⟩, .live ⟨9549, by decide⟩),
  (.live ⟨9550, by decide⟩, .live ⟨9551, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨9552, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨9553, by decide⟩),
  (.live ⟨9554, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨9555, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨9556, by decide⟩, .live ⟨9557, by decide⟩),
  (.live ⟨9558, by decide⟩, .live ⟨9559, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨9560, by decide⟩),
  (.live ⟨9561, by decide⟩, .live ⟨9562, by decide⟩),
  (.live ⟨9563, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨9564, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨9565, by decide⟩, .live ⟨9566, by decide⟩),
  (.live ⟨9567, by decide⟩, .live ⟨9568, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨9569, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨9570, by decide⟩, .live ⟨9571, by decide⟩),
  (.live ⟨9572, by decide⟩, .live ⟨9573, by decide⟩),
  (.live ⟨9574, by decide⟩, .live ⟨9575, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true]⟩ [false,true,true,false,false,false,true,false,true,true,false], .live ⟨9576, by decide⟩),
  (.live ⟨9577, by decide⟩, .live ⟨9578, by decide⟩),
  (.live ⟨9579, by decide⟩, .live ⟨9580, by decide⟩),
  (.live ⟨9581, by decide⟩, .live ⟨9582, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨9583, by decide⟩),
  (.live ⟨9584, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨9585, by decide⟩),
  (.live ⟨9586, by decide⟩, .live ⟨9587, by decide⟩),
  (.live ⟨9588, by decide⟩, .live ⟨9589, by decide⟩),
  (.live ⟨9590, by decide⟩, .live ⟨9591, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨9592, by decide⟩),
  (.live ⟨9593, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨9594, by decide⟩, .live ⟨9595, by decide⟩),
  (.live ⟨9596, by decide⟩, .live ⟨9597, by decide⟩),
  (.live ⟨9598, by decide⟩, .live ⟨9599, by decide⟩),
  (.live ⟨9600, by decide⟩, .live ⟨9601, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨9602, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .live ⟨9603, by decide⟩),
  (.live ⟨9604, by decide⟩, .live ⟨9605, by decide⟩),
  (.live ⟨9606, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨9607, by decide⟩, .live ⟨9608, by decide⟩),
  (.live ⟨9609, by decide⟩, .live ⟨9610, by decide⟩),
  (.live ⟨9611, by decide⟩, .live ⟨9612, by decide⟩),
  (.live ⟨9613, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨9614, by decide⟩, .live ⟨9615, by decide⟩),
  (.live ⟨9616, by decide⟩, .live ⟨9617, by decide⟩),
  (.live ⟨9618, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨9619, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨9620, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨9621, by decide⟩),
  (.live ⟨9622, by decide⟩, .live ⟨9623, by decide⟩),
  (.live ⟨9624, by decide⟩, .live ⟨9625, by decide⟩),
  (.live ⟨9626, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨9627, by decide⟩, .live ⟨9628, by decide⟩),
  (.live ⟨9629, by decide⟩, .live ⟨9630, by decide⟩),
  (.live ⟨9631, by decide⟩, .live ⟨9632, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨9633, by decide⟩),
  (.live ⟨9634, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,false]⟩ [true,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨9635, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨9636, by decide⟩, .live ⟨9637, by decide⟩),
  (.live ⟨9638, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨9639, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨9640, by decide⟩, .live ⟨9641, by decide⟩),
  (.live ⟨9642, by decide⟩, .live ⟨9643, by decide⟩),
  (.live ⟨9644, by decide⟩, .live ⟨9645, by decide⟩),
  (.live ⟨9646, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨9647, by decide⟩, .live ⟨9648, by decide⟩),
  (.live ⟨9649, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨9650, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨9651, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.live ⟨9652, by decide⟩, .live ⟨9653, by decide⟩),
  (.live ⟨9654, by decide⟩, .live ⟨9655, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 6139 < data.size then data[k - 6139]'h else (.missing, .missing)
def part0 : List ℕ := [6139, 6140, 6141, 6142, 6143, 6144, 6145, 6146, 6147, 6148, 6149, 6150, 6151, 6152, 6153, 6154]
def part1 : List ℕ := [6155, 6156, 6157, 6158, 6159, 6160, 6161, 6162, 6163, 6164, 6165, 6166, 6167, 6168, 6169, 6170]
def part2 : List ℕ := [6171, 6172, 6173, 6174, 6175, 6176, 6177, 6178, 6179, 6180, 6181, 6182, 6183, 6184, 6185, 6186]
def part3 : List ℕ := [6187, 6188, 6189, 6190, 6191, 6192, 6193, 6194, 6195, 6196, 6197, 6198, 6199, 6200, 6201, 6202]
def part4 : List ℕ := [6203, 6204, 6205, 6206, 6207, 6208, 6209, 6210, 6211, 6212, 6213, 6214, 6215, 6216, 6217, 6218]
def part5 : List ℕ := [6219, 6220, 6221, 6222, 6223, 6224, 6225, 6226, 6227, 6228, 6229, 6230, 6231, 6232, 6233, 6234]
def part6 : List ℕ := [6235, 6236, 6237, 6238, 6239, 6240, 6241, 6242, 6243, 6244, 6245, 6246, 6247, 6248, 6249, 6250]
def part7 : List ℕ := [6251, 6252, 6253, 6254, 6255, 6256, 6257, 6258, 6259, 6260, 6261, 6262, 6263, 6264, 6265, 6266]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 6139 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 6139 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 6139 6267 := isem_of_all desc 10263 6139 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_06139
