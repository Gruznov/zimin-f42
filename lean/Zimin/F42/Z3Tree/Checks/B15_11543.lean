import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_11543`: parents 11543 … 11670

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 11543 11671` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_11543
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨16763, by decide⟩),
  (.live ⟨16764, by decide⟩, .live ⟨16765, by decide⟩),
  (.live ⟨16766, by decide⟩, .live ⟨16767, by decide⟩),
  (.live ⟨16768, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨16769, by decide⟩, .live ⟨16770, by decide⟩),
  (.live ⟨16771, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨16772, by decide⟩, .live ⟨16773, by decide⟩),
  (.live ⟨16774, by decide⟩, .live ⟨16775, by decide⟩),
  (.live ⟨16776, by decide⟩, .live ⟨16777, by decide⟩),
  (.live ⟨16778, by decide⟩, .live ⟨16779, by decide⟩),
  (.live ⟨16780, by decide⟩, .live ⟨16781, by decide⟩),
  (.live ⟨16782, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨16783, by decide⟩),
  (.live ⟨16784, by decide⟩, .live ⟨16785, by decide⟩),
  (.live ⟨16786, by decide⟩, .live ⟨16787, by decide⟩),
  (.live ⟨16788, by decide⟩, .live ⟨16789, by decide⟩),
  (.live ⟨16790, by decide⟩, .live ⟨16791, by decide⟩),
  (.live ⟨16792, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨16793, by decide⟩),
  (.live ⟨16794, by decide⟩, .live ⟨16795, by decide⟩),
  (.live ⟨16796, by decide⟩, .live ⟨16797, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨16798, by decide⟩),
  (.live ⟨16799, by decide⟩, .live ⟨16800, by decide⟩),
  (.live ⟨16801, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨16802, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨16803, by decide⟩),
  (.live ⟨16804, by decide⟩, .live ⟨16805, by decide⟩),
  (.live ⟨16806, by decide⟩, .live ⟨16807, by decide⟩),
  (.live ⟨16808, by decide⟩, .live ⟨16809, by decide⟩),
  (.live ⟨16810, by decide⟩, .live ⟨16811, by decide⟩),
  (.live ⟨16812, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨16813, by decide⟩, .live ⟨16814, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨16815, by decide⟩),
  (.live ⟨16816, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨16817, by decide⟩, .live ⟨16818, by decide⟩),
  (.live ⟨16819, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨16820, by decide⟩, .live ⟨16821, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨16822, by decide⟩),
  (.live ⟨16823, by decide⟩, .live ⟨16824, by decide⟩),
  (.live ⟨16825, by decide⟩, .live ⟨16826, by decide⟩),
  (.live ⟨16827, by decide⟩, .live ⟨16828, by decide⟩),
  (.live ⟨16829, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨16830, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨16831, by decide⟩, .live ⟨16832, by decide⟩),
  (.live ⟨16833, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨16834, by decide⟩, .live ⟨16835, by decide⟩),
  (.live ⟨16836, by decide⟩, .live ⟨16837, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨16838, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨16839, by decide⟩),
  (.live ⟨16840, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨16841, by decide⟩, .live ⟨16842, by decide⟩),
  (.live ⟨16843, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨16844, by decide⟩, .live ⟨16845, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨16846, by decide⟩),
  (.live ⟨16847, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨16848, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨16849, by decide⟩),
  (.live ⟨16850, by decide⟩, .live ⟨16851, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨16852, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false], .live ⟨16853, by decide⟩),
  (.live ⟨16854, by decide⟩, .live ⟨16855, by decide⟩),
  (.live ⟨16856, by decide⟩, .live ⟨16857, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,false,true,false], .live ⟨16858, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨16859, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨16860, by decide⟩),
  (.live ⟨16861, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨16862, by decide⟩, .live ⟨16863, by decide⟩),
  (.live ⟨16864, by decide⟩, .live ⟨16865, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨16866, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨16867, by decide⟩),
  (.live ⟨16868, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨16869, by decide⟩, .live ⟨16870, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨16871, by decide⟩),
  (.live ⟨16872, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨16873, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨16874, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨16875, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨16876, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨16877, by decide⟩),
  (.live ⟨16878, by decide⟩, .live ⟨16879, by decide⟩),
  (.live ⟨16880, by decide⟩, .live ⟨16881, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨16882, by decide⟩),
  (.live ⟨16883, by decide⟩, .live ⟨16884, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,true,false,false,true,false], .live ⟨16885, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨16886, by decide⟩),
  (.live ⟨16887, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨16888, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨16889, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,false], .live ⟨16890, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false], .live ⟨16891, by decide⟩),
  (.live ⟨16892, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨16893, by decide⟩, .live ⟨16894, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨16895, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨16896, by decide⟩),
  (.live ⟨16897, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨16898, by decide⟩, .live ⟨16899, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨16900, by decide⟩),
  (.live ⟨16901, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨16902, by decide⟩),
  (.live ⟨16903, by decide⟩, .live ⟨16904, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,true,true,false,true,false], .live ⟨16905, by decide⟩),
  (.live ⟨16906, by decide⟩, .live ⟨16907, by decide⟩),
  (.live ⟨16908, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨16909, by decide⟩, .live ⟨16910, by decide⟩),
  (.live ⟨16911, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨16912, by decide⟩, .live ⟨16913, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨16914, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨16915, by decide⟩),
  (.live ⟨16916, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨16917, by decide⟩),
  (.live ⟨16918, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨16919, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨16920, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨16921, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,true,false,true,false], .live ⟨16922, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,true,true,false,false,true,false], .live ⟨16923, by decide⟩),
  (.live ⟨16924, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨16925, by decide⟩, .live ⟨16926, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .live ⟨16927, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨16928, by decide⟩),
  (.live ⟨16929, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨16930, by decide⟩, .live ⟨16931, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 11543 < data.size then data[k - 11543]'h else (.missing, .missing)
def part0 : List ℕ := [11543, 11544, 11545, 11546, 11547, 11548, 11549, 11550, 11551, 11552, 11553, 11554, 11555, 11556, 11557, 11558]
def part1 : List ℕ := [11559, 11560, 11561, 11562, 11563, 11564, 11565, 11566, 11567, 11568, 11569, 11570, 11571, 11572, 11573, 11574]
def part2 : List ℕ := [11575, 11576, 11577, 11578, 11579, 11580, 11581, 11582, 11583, 11584, 11585, 11586, 11587, 11588, 11589, 11590]
def part3 : List ℕ := [11591, 11592, 11593, 11594, 11595, 11596, 11597, 11598, 11599, 11600, 11601, 11602, 11603, 11604, 11605, 11606]
def part4 : List ℕ := [11607, 11608, 11609, 11610, 11611, 11612, 11613, 11614, 11615, 11616, 11617, 11618, 11619, 11620, 11621, 11622]
def part5 : List ℕ := [11623, 11624, 11625, 11626, 11627, 11628, 11629, 11630, 11631, 11632, 11633, 11634, 11635, 11636, 11637, 11638]
def part6 : List ℕ := [11639, 11640, 11641, 11642, 11643, 11644, 11645, 11646, 11647, 11648, 11649, 11650, 11651, 11652, 11653, 11654]
def part7 : List ℕ := [11655, 11656, 11657, 11658, 11659, 11660, 11661, 11662, 11663, 11664, 11665, 11666, 11667, 11668, 11669, 11670]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 11543 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 11543 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 11543 11671 := isem_of_all desc 21353 11543 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_11543
