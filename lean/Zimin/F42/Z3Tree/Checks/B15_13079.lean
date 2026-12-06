import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_13079`: parents 13079 … 13206

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 13079 13207` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_13079
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨18735, by decide⟩),
  (.live ⟨18736, by decide⟩, .live ⟨18737, by decide⟩),
  (.live ⟨18738, by decide⟩, .live ⟨18739, by decide⟩),
  (.live ⟨18740, by decide⟩, .live ⟨18741, by decide⟩),
  (.live ⟨18742, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨18743, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .live ⟨18744, by decide⟩),
  (.live ⟨18745, by decide⟩, .live ⟨18746, by decide⟩),
  (.live ⟨18747, by decide⟩, .live ⟨18748, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,false], .live ⟨18749, by decide⟩),
  (.live ⟨18750, by decide⟩, .live ⟨18751, by decide⟩),
  (.live ⟨18752, by decide⟩, .live ⟨18753, by decide⟩),
  (.live ⟨18754, by decide⟩, .live ⟨18755, by decide⟩),
  (.live ⟨18756, by decide⟩, .live ⟨18757, by decide⟩),
  (.live ⟨18758, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨18759, by decide⟩),
  (.live ⟨18760, by decide⟩, .live ⟨18761, by decide⟩),
  (.live ⟨18762, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨18763, by decide⟩),
  (.live ⟨18764, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨18765, by decide⟩, .live ⟨18766, by decide⟩),
  (.live ⟨18767, by decide⟩, .live ⟨18768, by decide⟩),
  (.live ⟨18769, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨18770, by decide⟩),
  (.live ⟨18771, by decide⟩, .live ⟨18772, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨18773, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨18774, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨18775, by decide⟩, .live ⟨18776, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨18777, by decide⟩),
  (.live ⟨18778, by decide⟩, .live ⟨18779, by decide⟩),
  (.live ⟨18780, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨18781, by decide⟩),
  (.live ⟨18782, by decide⟩, .live ⟨18783, by decide⟩),
  (.live ⟨18784, by decide⟩, .live ⟨18785, by decide⟩),
  (.live ⟨18786, by decide⟩, .live ⟨18787, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨18788, by decide⟩),
  (.live ⟨18789, by decide⟩, .live ⟨18790, by decide⟩),
  (.live ⟨18791, by decide⟩, .live ⟨18792, by decide⟩),
  (.live ⟨18793, by decide⟩, .live ⟨18794, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,false], .live ⟨18795, by decide⟩),
  (.live ⟨18796, by decide⟩, .live ⟨18797, by decide⟩),
  (.live ⟨18798, by decide⟩, .live ⟨18799, by decide⟩),
  (.live ⟨18800, by decide⟩, .live ⟨18801, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨18802, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨18803, by decide⟩),
  (.live ⟨18804, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨18805, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨18806, by decide⟩, .live ⟨18807, by decide⟩),
  (.live ⟨18808, by decide⟩, .live ⟨18809, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨18810, by decide⟩),
  (.live ⟨18811, by decide⟩, .live ⟨18812, by decide⟩),
  (.live ⟨18813, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨18814, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨18815, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨18816, by decide⟩),
  (.live ⟨18817, by decide⟩, .live ⟨18818, by decide⟩),
  (.live ⟨18819, by decide⟩, .live ⟨18820, by decide⟩),
  (.live ⟨18821, by decide⟩, .live ⟨18822, by decide⟩),
  (.live ⟨18823, by decide⟩, .live ⟨18824, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,true,false], .live ⟨18825, by decide⟩),
  (.live ⟨18826, by decide⟩, .live ⟨18827, by decide⟩),
  (.live ⟨18828, by decide⟩, .live ⟨18829, by decide⟩),
  (.live ⟨18830, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨18831, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨18832, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨18833, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨18834, by decide⟩),
  (.live ⟨18835, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨18836, by decide⟩, .live ⟨18837, by decide⟩),
  (.live ⟨18838, by decide⟩, .live ⟨18839, by decide⟩),
  (.live ⟨18840, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨18841, by decide⟩, .live ⟨18842, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨18843, by decide⟩),
  (.live ⟨18844, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨18845, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨18846, by decide⟩),
  (.live ⟨18847, by decide⟩, .live ⟨18848, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨18849, by decide⟩),
  (.live ⟨18850, by decide⟩, .live ⟨18851, by decide⟩),
  (.live ⟨18852, by decide⟩, .live ⟨18853, by decide⟩),
  (.live ⟨18854, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨18855, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.live ⟨18856, by decide⟩, .live ⟨18857, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨18858, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨18859, by decide⟩, .live ⟨18860, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨18861, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨18862, by decide⟩, .live ⟨18863, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨18864, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨18865, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨18866, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨18867, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨18868, by decide⟩),
  (.live ⟨18869, by decide⟩, .live ⟨18870, by decide⟩),
  (.live ⟨18871, by decide⟩, .live ⟨18872, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨18873, by decide⟩),
  (.live ⟨18874, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨18875, by decide⟩, .live ⟨18876, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨18877, by decide⟩),
  (.live ⟨18878, by decide⟩, .live ⟨18879, by decide⟩),
  (.live ⟨18880, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨18881, by decide⟩),
  (.live ⟨18882, by decide⟩, .live ⟨18883, by decide⟩),
  (.live ⟨18884, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨18885, by decide⟩, .live ⟨18886, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨18887, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨18888, by decide⟩, .live ⟨18889, by decide⟩),
  (.live ⟨18890, by decide⟩, .live ⟨18891, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨18892, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨18893, by decide⟩),
  (.live ⟨18894, by decide⟩, .live ⟨18895, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,true,false], .live ⟨18896, by decide⟩),
  (.live ⟨18897, by decide⟩, .live ⟨18898, by decide⟩),
  (.live ⟨18899, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨18900, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨18901, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 13079) (.missing, .missing)
def part0 : List ℕ := [13079, 13080, 13081, 13082, 13083, 13084, 13085, 13086, 13087, 13088, 13089, 13090, 13091, 13092, 13093, 13094]
def part1 : List ℕ := [13095, 13096, 13097, 13098, 13099, 13100, 13101, 13102, 13103, 13104, 13105, 13106, 13107, 13108, 13109, 13110]
def part2 : List ℕ := [13111, 13112, 13113, 13114, 13115, 13116, 13117, 13118, 13119, 13120, 13121, 13122, 13123, 13124, 13125, 13126]
def part3 : List ℕ := [13127, 13128, 13129, 13130, 13131, 13132, 13133, 13134, 13135, 13136, 13137, 13138, 13139, 13140, 13141, 13142]
def part4 : List ℕ := [13143, 13144, 13145, 13146, 13147, 13148, 13149, 13150, 13151, 13152, 13153, 13154, 13155, 13156, 13157, 13158]
def part5 : List ℕ := [13159, 13160, 13161, 13162, 13163, 13164, 13165, 13166, 13167, 13168, 13169, 13170, 13171, 13172, 13173, 13174]
def part6 : List ℕ := [13175, 13176, 13177, 13178, 13179, 13180, 13181, 13182, 13183, 13184, 13185, 13186, 13187, 13188, 13189, 13190]
def part7 : List ℕ := [13191, 13192, 13193, 13194, 13195, 13196, 13197, 13198, 13199, 13200, 13201, 13202, 13203, 13204, 13205, 13206]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 13079 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 13079 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 13079 13207 := isem_of_all desc 21353 13079 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_13079
