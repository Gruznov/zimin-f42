import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_07599`: parents 7599 … 7726

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 7599 7727` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_07599
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨11479, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨11480, by decide⟩, .live ⟨11481, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨11482, by decide⟩),
  (.live ⟨11483, by decide⟩, .live ⟨11484, by decide⟩),
  (.live ⟨11485, by decide⟩, .live ⟨11486, by decide⟩),
  (.live ⟨11487, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨11488, by decide⟩, .live ⟨11489, by decide⟩),
  (.live ⟨11490, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨11491, by decide⟩, .live ⟨11492, by decide⟩),
  (.live ⟨11493, by decide⟩, .live ⟨11494, by decide⟩),
  (.live ⟨11495, by decide⟩, .live ⟨11496, by decide⟩),
  (.live ⟨11497, by decide⟩, .live ⟨11498, by decide⟩),
  (.live ⟨11499, by decide⟩, .live ⟨11500, by decide⟩),
  (.live ⟨11501, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨11502, by decide⟩),
  (.live ⟨11503, by decide⟩, .live ⟨11504, by decide⟩),
  (.live ⟨11505, by decide⟩, .live ⟨11506, by decide⟩),
  (.live ⟨11507, by decide⟩, .live ⟨11508, by decide⟩),
  (.live ⟨11509, by decide⟩, .live ⟨11510, by decide⟩),
  (.live ⟨11511, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨11512, by decide⟩),
  (.live ⟨11513, by decide⟩, .live ⟨11514, by decide⟩),
  (.live ⟨11515, by decide⟩, .live ⟨11516, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨11517, by decide⟩),
  (.live ⟨11518, by decide⟩, .live ⟨11519, by decide⟩),
  (.live ⟨11520, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨11521, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨11522, by decide⟩),
  (.live ⟨11523, by decide⟩, .live ⟨11524, by decide⟩),
  (.live ⟨11525, by decide⟩, .live ⟨11526, by decide⟩),
  (.live ⟨11527, by decide⟩, .live ⟨11528, by decide⟩),
  (.live ⟨11529, by decide⟩, .live ⟨11530, by decide⟩),
  (.live ⟨11531, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨11532, by decide⟩, .live ⟨11533, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨11534, by decide⟩),
  (.live ⟨11535, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨11536, by decide⟩, .live ⟨11537, by decide⟩),
  (.live ⟨11538, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨11539, by decide⟩, .live ⟨11540, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨11541, by decide⟩),
  (.live ⟨11542, by decide⟩, .live ⟨11543, by decide⟩),
  (.live ⟨11544, by decide⟩, .live ⟨11545, by decide⟩),
  (.live ⟨11546, by decide⟩, .live ⟨11547, by decide⟩),
  (.live ⟨11548, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨11549, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨11550, by decide⟩, .live ⟨11551, by decide⟩),
  (.live ⟨11552, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11553, by decide⟩),
  (.live ⟨11554, by decide⟩, .live ⟨11555, by decide⟩),
  (.live ⟨11556, by decide⟩, .live ⟨11557, by decide⟩),
  (.live ⟨11558, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨11559, by decide⟩),
  (.live ⟨11560, by decide⟩, .live ⟨11561, by decide⟩),
  (.live ⟨11562, by decide⟩, .live ⟨11563, by decide⟩),
  (.live ⟨11564, by decide⟩, .live ⟨11565, by decide⟩),
  (.live ⟨11566, by decide⟩, .live ⟨11567, by decide⟩),
  (.live ⟨11568, by decide⟩, .live ⟨11569, by decide⟩),
  (.live ⟨11570, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨11571, by decide⟩, .live ⟨11572, by decide⟩),
  (.live ⟨11573, by decide⟩, .live ⟨11574, by decide⟩),
  (.live ⟨11575, by decide⟩, .live ⟨11576, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨11577, by decide⟩),
  (.live ⟨11578, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨11579, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.live ⟨11580, by decide⟩, .live ⟨11581, by decide⟩),
  (.live ⟨11582, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨11583, by decide⟩, .live ⟨11584, by decide⟩),
  (.live ⟨11585, by decide⟩, .live ⟨11586, by decide⟩),
  (.live ⟨11587, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨11588, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨11589, by decide⟩, .live ⟨11590, by decide⟩),
  (.live ⟨11591, by decide⟩, .live ⟨11592, by decide⟩),
  (.live ⟨11593, by decide⟩, .live ⟨11594, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨11595, by decide⟩),
  (.live ⟨11596, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨11597, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨11598, by decide⟩),
  (.live ⟨11599, by decide⟩, .live ⟨11600, by decide⟩),
  (.live ⟨11601, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨11602, by decide⟩, .live ⟨11603, by decide⟩),
  (.live ⟨11604, by decide⟩, .live ⟨11605, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨11606, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨11607, by decide⟩),
  (.live ⟨11608, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨11609, by decide⟩, .live ⟨11610, by decide⟩),
  (.live ⟨11611, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨11612, by decide⟩, .live ⟨11613, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨11614, by decide⟩),
  (.live ⟨11615, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨11616, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨11617, by decide⟩),
  (.live ⟨11618, by decide⟩, .live ⟨11619, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨11620, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,true,false], .live ⟨11621, by decide⟩),
  (.live ⟨11622, by decide⟩, .live ⟨11623, by decide⟩),
  (.live ⟨11624, by decide⟩, .live ⟨11625, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,false,true,false], .live ⟨11626, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨11627, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨11628, by decide⟩),
  (.live ⟨11629, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨11630, by decide⟩, .live ⟨11631, by decide⟩),
  (.live ⟨11632, by decide⟩, .live ⟨11633, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨11634, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨11635, by decide⟩),
  (.live ⟨11636, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨11637, by decide⟩, .live ⟨11638, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨11639, by decide⟩),
  (.live ⟨11640, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨11641, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨11642, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨11643, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨11644, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨11645, by decide⟩),
  (.live ⟨11646, by decide⟩, .live ⟨11647, by decide⟩),
  (.live ⟨11648, by decide⟩, .live ⟨11649, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨11650, by decide⟩),
  (.live ⟨11651, by decide⟩, .live ⟨11652, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,true,false,false,true,false], .live ⟨11653, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨11654, by decide⟩),
  (.live ⟨11655, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨11656, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨11657, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,true,false], .live ⟨11658, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,true,true,false,false,true,false], .live ⟨11659, by decide⟩),
  (.live ⟨11660, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨11661, by decide⟩, .live ⟨11662, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 7599 < data.size then data[k - 7599]'h else (.missing, .missing)
def part0 : List ℕ := [7599, 7600, 7601, 7602, 7603, 7604, 7605, 7606, 7607, 7608, 7609, 7610, 7611, 7612, 7613, 7614]
def part1 : List ℕ := [7615, 7616, 7617, 7618, 7619, 7620, 7621, 7622, 7623, 7624, 7625, 7626, 7627, 7628, 7629, 7630]
def part2 : List ℕ := [7631, 7632, 7633, 7634, 7635, 7636, 7637, 7638, 7639, 7640, 7641, 7642, 7643, 7644, 7645, 7646]
def part3 : List ℕ := [7647, 7648, 7649, 7650, 7651, 7652, 7653, 7654, 7655, 7656, 7657, 7658, 7659, 7660, 7661, 7662]
def part4 : List ℕ := [7663, 7664, 7665, 7666, 7667, 7668, 7669, 7670, 7671, 7672, 7673, 7674, 7675, 7676, 7677, 7678]
def part5 : List ℕ := [7679, 7680, 7681, 7682, 7683, 7684, 7685, 7686, 7687, 7688, 7689, 7690, 7691, 7692, 7693, 7694]
def part6 : List ℕ := [7695, 7696, 7697, 7698, 7699, 7700, 7701, 7702, 7703, 7704, 7705, 7706, 7707, 7708, 7709, 7710]
def part7 : List ℕ := [7711, 7712, 7713, 7714, 7715, 7716, 7717, 7718, 7719, 7720, 7721, 7722, 7723, 7724, 7725, 7726]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 7599 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 7599 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 7599 7727 := isem_of_all desc 15115 7599 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_07599
