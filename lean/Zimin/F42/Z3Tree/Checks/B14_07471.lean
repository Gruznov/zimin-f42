import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_07471`: parents 7471 … 7598

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 7471 7599` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_07471
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨11298, by decide⟩, .live ⟨11299, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨11300, by decide⟩),
  (.live ⟨11301, by decide⟩, .live ⟨11302, by decide⟩),
  (.live ⟨11303, by decide⟩, .live ⟨11304, by decide⟩),
  (.live ⟨11305, by decide⟩, .live ⟨11306, by decide⟩),
  (.live ⟨11307, by decide⟩, .live ⟨11308, by decide⟩),
  (.live ⟨11309, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨11310, by decide⟩),
  (.live ⟨11311, by decide⟩, .live ⟨11312, by decide⟩),
  (.live ⟨11313, by decide⟩, .live ⟨11314, by decide⟩),
  (.live ⟨11315, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨11316, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨11317, by decide⟩),
  (.live ⟨11318, by decide⟩, .live ⟨11319, by decide⟩),
  (.live ⟨11320, by decide⟩, .live ⟨11321, by decide⟩),
  (.live ⟨11322, by decide⟩, .live ⟨11323, by decide⟩),
  (.live ⟨11324, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨11325, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨11326, by decide⟩),
  (.live ⟨11327, by decide⟩, .live ⟨11328, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨11329, by decide⟩),
  (.live ⟨11330, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨11331, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨11332, by decide⟩),
  (.live ⟨11333, by decide⟩, .live ⟨11334, by decide⟩),
  (.live ⟨11335, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨11336, by decide⟩),
  (.live ⟨11337, by decide⟩, .live ⟨11338, by decide⟩),
  (.live ⟨11339, by decide⟩, .live ⟨11340, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11341, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨11342, by decide⟩),
  (.live ⟨11343, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨11344, by decide⟩, .live ⟨11345, by decide⟩),
  (.live ⟨11346, by decide⟩, .live ⟨11347, by decide⟩),
  (.live ⟨11348, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.live ⟨11349, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨11350, by decide⟩),
  (.live ⟨11351, by decide⟩, .live ⟨11352, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨11353, by decide⟩),
  (.live ⟨11354, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨11355, by decide⟩, .live ⟨11356, by decide⟩),
  (.live ⟨11357, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨11358, by decide⟩, .live ⟨11359, by decide⟩),
  (.live ⟨11360, by decide⟩, .live ⟨11361, by decide⟩),
  (.live ⟨11362, by decide⟩, .live ⟨11363, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨11364, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨11365, by decide⟩, .live ⟨11366, by decide⟩),
  (.live ⟨11367, by decide⟩, .live ⟨11368, by decide⟩),
  (.live ⟨11369, by decide⟩, .live ⟨11370, by decide⟩),
  (.live ⟨11371, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨11372, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨11373, by decide⟩, .live ⟨11374, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨11375, by decide⟩),
  (.live ⟨11376, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨11377, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨11378, by decide⟩),
  (.live ⟨11379, by decide⟩, .live ⟨11380, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨11381, by decide⟩),
  (.live ⟨11382, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨11383, by decide⟩, .live ⟨11384, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨11385, by decide⟩),
  (.live ⟨11386, by decide⟩, .live ⟨11387, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨11388, by decide⟩),
  (.live ⟨11389, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨11390, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨11391, by decide⟩, .live ⟨11392, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨11393, by decide⟩),
  (.live ⟨11394, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11395, by decide⟩),
  (.live ⟨11396, by decide⟩, .live ⟨11397, by decide⟩),
  (.live ⟨11398, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨11399, by decide⟩),
  (.live ⟨11400, by decide⟩, .live ⟨11401, by decide⟩),
  (.live ⟨11402, by decide⟩, .live ⟨11403, by decide⟩),
  (.live ⟨11404, by decide⟩, .live ⟨11405, by decide⟩),
  (.live ⟨11406, by decide⟩, .live ⟨11407, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨11408, by decide⟩),
  (.live ⟨11409, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨11410, by decide⟩, .live ⟨11411, by decide⟩),
  (.live ⟨11412, by decide⟩, .live ⟨11413, by decide⟩),
  (.live ⟨11414, by decide⟩, .live ⟨11415, by decide⟩),
  (.live ⟨11416, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨11417, by decide⟩),
  (.live ⟨11418, by decide⟩, .live ⟨11419, by decide⟩),
  (.live ⟨11420, by decide⟩, .live ⟨11421, by decide⟩),
  (.live ⟨11422, by decide⟩, .live ⟨11423, by decide⟩),
  (.live ⟨11424, by decide⟩, .live ⟨11425, by decide⟩),
  (.live ⟨11426, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨11427, by decide⟩),
  (.live ⟨11428, by decide⟩, .live ⟨11429, by decide⟩),
  (.live ⟨11430, by decide⟩, .live ⟨11431, by decide⟩),
  (.live ⟨11432, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨11433, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨11434, by decide⟩),
  (.live ⟨11435, by decide⟩, .live ⟨11436, by decide⟩),
  (.live ⟨11437, by decide⟩, .live ⟨11438, by decide⟩),
  (.live ⟨11439, by decide⟩, .live ⟨11440, by decide⟩),
  (.live ⟨11441, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨11442, by decide⟩, .live ⟨11443, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨11444, by decide⟩),
  (.live ⟨11445, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨11446, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨11447, by decide⟩),
  (.live ⟨11448, by decide⟩, .live ⟨11449, by decide⟩),
  (.live ⟨11450, by decide⟩, .live ⟨11451, by decide⟩),
  (.live ⟨11452, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨11453, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨11454, by decide⟩),
  (.live ⟨11455, by decide⟩, .live ⟨11456, by decide⟩),
  (.live ⟨11457, by decide⟩, .live ⟨11458, by decide⟩),
  (.live ⟨11459, by decide⟩, .live ⟨11460, by decide⟩),
  (.live ⟨11461, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨11462, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨11463, by decide⟩, .live ⟨11464, by decide⟩),
  (.live ⟨11465, by decide⟩, .live ⟨11466, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11467, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨11468, by decide⟩),
  (.live ⟨11469, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨11470, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨11471, by decide⟩, .live ⟨11472, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨11473, by decide⟩),
  (.live ⟨11474, by decide⟩, .live ⟨11475, by decide⟩),
  (.live ⟨11476, by decide⟩, .live ⟨11477, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨11478, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 7471 < data.size then data[k - 7471]'h else (.missing, .missing)
def part0 : List ℕ := [7471, 7472, 7473, 7474, 7475, 7476, 7477, 7478, 7479, 7480, 7481, 7482, 7483, 7484, 7485, 7486]
def part1 : List ℕ := [7487, 7488, 7489, 7490, 7491, 7492, 7493, 7494, 7495, 7496, 7497, 7498, 7499, 7500, 7501, 7502]
def part2 : List ℕ := [7503, 7504, 7505, 7506, 7507, 7508, 7509, 7510, 7511, 7512, 7513, 7514, 7515, 7516, 7517, 7518]
def part3 : List ℕ := [7519, 7520, 7521, 7522, 7523, 7524, 7525, 7526, 7527, 7528, 7529, 7530, 7531, 7532, 7533, 7534]
def part4 : List ℕ := [7535, 7536, 7537, 7538, 7539, 7540, 7541, 7542, 7543, 7544, 7545, 7546, 7547, 7548, 7549, 7550]
def part5 : List ℕ := [7551, 7552, 7553, 7554, 7555, 7556, 7557, 7558, 7559, 7560, 7561, 7562, 7563, 7564, 7565, 7566]
def part6 : List ℕ := [7567, 7568, 7569, 7570, 7571, 7572, 7573, 7574, 7575, 7576, 7577, 7578, 7579, 7580, 7581, 7582]
def part7 : List ℕ := [7583, 7584, 7585, 7586, 7587, 7588, 7589, 7590, 7591, 7592, 7593, 7594, 7595, 7596, 7597, 7598]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 7471 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 7471 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 7471 7599 := isem_of_all desc 15115 7471 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_07471
