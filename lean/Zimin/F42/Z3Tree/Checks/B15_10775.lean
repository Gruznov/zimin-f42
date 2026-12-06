import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_10775`: parents 10775 … 10902

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 10775 10903` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_10775
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨15733, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨15734, by decide⟩, .live ⟨15735, by decide⟩),
  (.live ⟨15736, by decide⟩, .live ⟨15737, by decide⟩),
  (.live ⟨15738, by decide⟩, .live ⟨15739, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨15740, by decide⟩),
  (.live ⟨15741, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨15742, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨15743, by decide⟩),
  (.live ⟨15744, by decide⟩, .live ⟨15745, by decide⟩),
  (.live ⟨15746, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨15747, by decide⟩, .live ⟨15748, by decide⟩),
  (.live ⟨15749, by decide⟩, .live ⟨15750, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨15751, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨15752, by decide⟩),
  (.live ⟨15753, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨15754, by decide⟩, .live ⟨15755, by decide⟩),
  (.live ⟨15756, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨15757, by decide⟩, .live ⟨15758, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨15759, by decide⟩),
  (.live ⟨15760, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨15761, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨15762, by decide⟩),
  (.live ⟨15763, by decide⟩, .live ⟨15764, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨15765, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,true,false], .live ⟨15766, by decide⟩),
  (.live ⟨15767, by decide⟩, .live ⟨15768, by decide⟩),
  (.live ⟨15769, by decide⟩, .live ⟨15770, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,false,false,true,false], .live ⟨15771, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨15772, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨15773, by decide⟩),
  (.live ⟨15774, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨15775, by decide⟩, .live ⟨15776, by decide⟩),
  (.live ⟨15777, by decide⟩, .live ⟨15778, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨15779, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨15780, by decide⟩),
  (.live ⟨15781, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨15782, by decide⟩, .live ⟨15783, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨15784, by decide⟩),
  (.live ⟨15785, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨15786, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨15787, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨15788, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨15789, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨15790, by decide⟩),
  (.live ⟨15791, by decide⟩, .live ⟨15792, by decide⟩),
  (.live ⟨15793, by decide⟩, .live ⟨15794, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨15795, by decide⟩),
  (.live ⟨15796, by decide⟩, .live ⟨15797, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,true,false,false,true,false], .live ⟨15798, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨15799, by decide⟩),
  (.live ⟨15800, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨15801, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨15802, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,true,false], .live ⟨15803, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,true,true,false,false,true,false], .live ⟨15804, by decide⟩),
  (.live ⟨15805, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨15806, by decide⟩, .live ⟨15807, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨15808, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨15809, by decide⟩),
  (.live ⟨15810, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨15811, by decide⟩, .live ⟨15812, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨15813, by decide⟩),
  (.live ⟨15814, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨15815, by decide⟩, .live ⟨15816, by decide⟩),
  (.live ⟨15817, by decide⟩, .live ⟨15818, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,false], .live ⟨15819, by decide⟩),
  (.live ⟨15820, by decide⟩, .live ⟨15821, by decide⟩),
  (.live ⟨15822, by decide⟩, .live ⟨15823, by decide⟩),
  (.live ⟨15824, by decide⟩, .live ⟨15825, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,false], .live ⟨15826, by decide⟩),
  (.live ⟨15827, by decide⟩, .live ⟨15828, by decide⟩),
  (.live ⟨15829, by decide⟩, .live ⟨15830, by decide⟩),
  (.live ⟨15831, by decide⟩, .live ⟨15832, by decide⟩),
  (.live ⟨15833, by decide⟩, .live ⟨15834, by decide⟩),
  (.live ⟨15835, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,false], .live ⟨15836, by decide⟩),
  (.live ⟨15837, by decide⟩, .live ⟨15838, by decide⟩),
  (.live ⟨15839, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨15840, by decide⟩, .live ⟨15841, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨15842, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨15843, by decide⟩),
  (.live ⟨15844, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨15845, by decide⟩),
  (.live ⟨15846, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨15847, by decide⟩, .live ⟨15848, by decide⟩),
  (.live ⟨15849, by decide⟩, .live ⟨15850, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨15851, by decide⟩),
  (.live ⟨15852, by decide⟩, .live ⟨15853, by decide⟩),
  (.live ⟨15854, by decide⟩, .live ⟨15855, by decide⟩),
  (.live ⟨15856, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨15857, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨15858, by decide⟩),
  (.live ⟨15859, by decide⟩, .live ⟨15860, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨15861, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨15862, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨15863, by decide⟩),
  (.live ⟨15864, by decide⟩, .live ⟨15865, by decide⟩),
  (.live ⟨15866, by decide⟩, .live ⟨15867, by decide⟩),
  (.live ⟨15868, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨15869, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨15870, by decide⟩, .live ⟨15871, by decide⟩),
  (.live ⟨15872, by decide⟩, .live ⟨15873, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨15874, by decide⟩),
  (.live ⟨15875, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨15876, by decide⟩, .live ⟨15877, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨15878, by decide⟩),
  (.live ⟨15879, by decide⟩, .live ⟨15880, by decide⟩),
  (.live ⟨15881, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨15882, by decide⟩),
  (.live ⟨15883, by decide⟩, .live ⟨15884, by decide⟩),
  (.live ⟨15885, by decide⟩, .live ⟨15886, by decide⟩),
  (.live ⟨15887, by decide⟩, .live ⟨15888, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,true,true,true,false,true,false], .live ⟨15889, by decide⟩),
  (.live ⟨15890, by decide⟩, .live ⟨15891, by decide⟩),
  (.live ⟨15892, by decide⟩, .live ⟨15893, by decide⟩),
  (.live ⟨15894, by decide⟩, .live ⟨15895, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨15896, by decide⟩),
  (.live ⟨15897, by decide⟩, .live ⟨15898, by decide⟩),
  (.live ⟨15899, by decide⟩, .live ⟨15900, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨15901, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,true,false], .live ⟨15902, by decide⟩),
  (.live ⟨15903, by decide⟩, .live ⟨15904, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 10775 < data.size then data[k - 10775]'h else (.missing, .missing)
def part0 : List ℕ := [10775, 10776, 10777, 10778, 10779, 10780, 10781, 10782, 10783, 10784, 10785, 10786, 10787, 10788, 10789, 10790]
def part1 : List ℕ := [10791, 10792, 10793, 10794, 10795, 10796, 10797, 10798, 10799, 10800, 10801, 10802, 10803, 10804, 10805, 10806]
def part2 : List ℕ := [10807, 10808, 10809, 10810, 10811, 10812, 10813, 10814, 10815, 10816, 10817, 10818, 10819, 10820, 10821, 10822]
def part3 : List ℕ := [10823, 10824, 10825, 10826, 10827, 10828, 10829, 10830, 10831, 10832, 10833, 10834, 10835, 10836, 10837, 10838]
def part4 : List ℕ := [10839, 10840, 10841, 10842, 10843, 10844, 10845, 10846, 10847, 10848, 10849, 10850, 10851, 10852, 10853, 10854]
def part5 : List ℕ := [10855, 10856, 10857, 10858, 10859, 10860, 10861, 10862, 10863, 10864, 10865, 10866, 10867, 10868, 10869, 10870]
def part6 : List ℕ := [10871, 10872, 10873, 10874, 10875, 10876, 10877, 10878, 10879, 10880, 10881, 10882, 10883, 10884, 10885, 10886]
def part7 : List ℕ := [10887, 10888, 10889, 10890, 10891, 10892, 10893, 10894, 10895, 10896, 10897, 10898, 10899, 10900, 10901, 10902]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 10775 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 10775 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 10775 10903 := isem_of_all desc 21353 10775 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_10775
