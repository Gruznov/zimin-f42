import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_08367`: parents 8367 … 8494

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 8367 8495` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_08367
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨12518, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨12519, by decide⟩, .live ⟨12520, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨12521, by decide⟩),
  (.live ⟨12522, by decide⟩, .live ⟨12523, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨12524, by decide⟩),
  (.live ⟨12525, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨12526, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨12527, by decide⟩, .live ⟨12528, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨12529, by decide⟩),
  (.live ⟨12530, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨12531, by decide⟩),
  (.live ⟨12532, by decide⟩, .live ⟨12533, by decide⟩),
  (.live ⟨12534, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨12535, by decide⟩),
  (.live ⟨12536, by decide⟩, .live ⟨12537, by decide⟩),
  (.live ⟨12538, by decide⟩, .live ⟨12539, by decide⟩),
  (.live ⟨12540, by decide⟩, .live ⟨12541, by decide⟩),
  (.live ⟨12542, by decide⟩, .live ⟨12543, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12544, by decide⟩),
  (.live ⟨12545, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨12546, by decide⟩, .live ⟨12547, by decide⟩),
  (.live ⟨12548, by decide⟩, .live ⟨12549, by decide⟩),
  (.live ⟨12550, by decide⟩, .live ⟨12551, by decide⟩),
  (.live ⟨12552, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨12553, by decide⟩),
  (.live ⟨12554, by decide⟩, .live ⟨12555, by decide⟩),
  (.live ⟨12556, by decide⟩, .live ⟨12557, by decide⟩),
  (.live ⟨12558, by decide⟩, .live ⟨12559, by decide⟩),
  (.live ⟨12560, by decide⟩, .live ⟨12561, by decide⟩),
  (.live ⟨12562, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨12563, by decide⟩),
  (.live ⟨12564, by decide⟩, .live ⟨12565, by decide⟩),
  (.live ⟨12566, by decide⟩, .live ⟨12567, by decide⟩),
  (.live ⟨12568, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨12569, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨12570, by decide⟩),
  (.live ⟨12571, by decide⟩, .live ⟨12572, by decide⟩),
  (.live ⟨12573, by decide⟩, .live ⟨12574, by decide⟩),
  (.live ⟨12575, by decide⟩, .live ⟨12576, by decide⟩),
  (.live ⟨12577, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨12578, by decide⟩, .live ⟨12579, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨12580, by decide⟩),
  (.live ⟨12581, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨12582, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨12583, by decide⟩),
  (.live ⟨12584, by decide⟩, .live ⟨12585, by decide⟩),
  (.live ⟨12586, by decide⟩, .live ⟨12587, by decide⟩),
  (.live ⟨12588, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨12589, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨12590, by decide⟩),
  (.live ⟨12591, by decide⟩, .live ⟨12592, by decide⟩),
  (.live ⟨12593, by decide⟩, .live ⟨12594, by decide⟩),
  (.live ⟨12595, by decide⟩, .live ⟨12596, by decide⟩),
  (.live ⟨12597, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨12598, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨12599, by decide⟩, .live ⟨12600, by decide⟩),
  (.live ⟨12601, by decide⟩, .live ⟨12602, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨12603, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨12604, by decide⟩),
  (.live ⟨12605, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨12606, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨12607, by decide⟩, .live ⟨12608, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨12609, by decide⟩),
  (.live ⟨12610, by decide⟩, .live ⟨12611, by decide⟩),
  (.live ⟨12612, by decide⟩, .live ⟨12613, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12614, by decide⟩),
  (.live ⟨12615, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨12616, by decide⟩, .live ⟨12617, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨12618, by decide⟩),
  (.live ⟨12619, by decide⟩, .live ⟨12620, by decide⟩),
  (.live ⟨12621, by decide⟩, .live ⟨12622, by decide⟩),
  (.live ⟨12623, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨12624, by decide⟩, .live ⟨12625, by decide⟩),
  (.live ⟨12626, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨12627, by decide⟩, .live ⟨12628, by decide⟩),
  (.live ⟨12629, by decide⟩, .live ⟨12630, by decide⟩),
  (.live ⟨12631, by decide⟩, .live ⟨12632, by decide⟩),
  (.live ⟨12633, by decide⟩, .live ⟨12634, by decide⟩),
  (.live ⟨12635, by decide⟩, .live ⟨12636, by decide⟩),
  (.live ⟨12637, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨12638, by decide⟩),
  (.live ⟨12639, by decide⟩, .live ⟨12640, by decide⟩),
  (.live ⟨12641, by decide⟩, .live ⟨12642, by decide⟩),
  (.live ⟨12643, by decide⟩, .live ⟨12644, by decide⟩),
  (.live ⟨12645, by decide⟩, .live ⟨12646, by decide⟩),
  (.live ⟨12647, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨12648, by decide⟩),
  (.live ⟨12649, by decide⟩, .live ⟨12650, by decide⟩),
  (.live ⟨12651, by decide⟩, .live ⟨12652, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12653, by decide⟩),
  (.live ⟨12654, by decide⟩, .live ⟨12655, by decide⟩),
  (.live ⟨12656, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨12657, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨12658, by decide⟩),
  (.live ⟨12659, by decide⟩, .live ⟨12660, by decide⟩),
  (.live ⟨12661, by decide⟩, .live ⟨12662, by decide⟩),
  (.live ⟨12663, by decide⟩, .live ⟨12664, by decide⟩),
  (.live ⟨12665, by decide⟩, .live ⟨12666, by decide⟩),
  (.live ⟨12667, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨12668, by decide⟩, .live ⟨12669, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨12670, by decide⟩),
  (.live ⟨12671, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨12672, by decide⟩, .live ⟨12673, by decide⟩),
  (.live ⟨12674, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨12675, by decide⟩, .live ⟨12676, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨12677, by decide⟩),
  (.live ⟨12678, by decide⟩, .live ⟨12679, by decide⟩),
  (.live ⟨12680, by decide⟩, .live ⟨12681, by decide⟩),
  (.live ⟨12682, by decide⟩, .live ⟨12683, by decide⟩),
  (.live ⟨12684, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨12685, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨12686, by decide⟩, .live ⟨12687, by decide⟩),
  (.live ⟨12688, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨12689, by decide⟩),
  (.live ⟨12690, by decide⟩, .live ⟨12691, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨12692, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨12693, by decide⟩),
  (.live ⟨12694, by decide⟩, .live ⟨12695, by decide⟩),
  (.live ⟨12696, by decide⟩, .live ⟨12697, by decide⟩),
  (.live ⟨12698, by decide⟩, .live ⟨12699, by decide⟩),
  (.live ⟨12700, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨12701, by decide⟩, .live ⟨12702, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨12703, by decide⟩),
  (.live ⟨12704, by decide⟩, .live ⟨12705, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨12706, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 8367 < data.size then data[k - 8367]'h else (.missing, .missing)
def part0 : List ℕ := [8367, 8368, 8369, 8370, 8371, 8372, 8373, 8374, 8375, 8376, 8377, 8378, 8379, 8380, 8381, 8382]
def part1 : List ℕ := [8383, 8384, 8385, 8386, 8387, 8388, 8389, 8390, 8391, 8392, 8393, 8394, 8395, 8396, 8397, 8398]
def part2 : List ℕ := [8399, 8400, 8401, 8402, 8403, 8404, 8405, 8406, 8407, 8408, 8409, 8410, 8411, 8412, 8413, 8414]
def part3 : List ℕ := [8415, 8416, 8417, 8418, 8419, 8420, 8421, 8422, 8423, 8424, 8425, 8426, 8427, 8428, 8429, 8430]
def part4 : List ℕ := [8431, 8432, 8433, 8434, 8435, 8436, 8437, 8438, 8439, 8440, 8441, 8442, 8443, 8444, 8445, 8446]
def part5 : List ℕ := [8447, 8448, 8449, 8450, 8451, 8452, 8453, 8454, 8455, 8456, 8457, 8458, 8459, 8460, 8461, 8462]
def part6 : List ℕ := [8463, 8464, 8465, 8466, 8467, 8468, 8469, 8470, 8471, 8472, 8473, 8474, 8475, 8476, 8477, 8478]
def part7 : List ℕ := [8479, 8480, 8481, 8482, 8483, 8484, 8485, 8486, 8487, 8488, 8489, 8490, 8491, 8492, 8493, 8494]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 8367 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 8367 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 8367 8495 := isem_of_all desc 15115 8367 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_08367
