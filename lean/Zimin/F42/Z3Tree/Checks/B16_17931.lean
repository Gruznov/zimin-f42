import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_17931`: parents 17931 … 18058

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 17931 18059` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_17931
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨24746, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨24747, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨24748, by decide⟩),
  (.live ⟨24749, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨24750, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨24751, by decide⟩, .live ⟨24752, by decide⟩),
  (.live ⟨24753, by decide⟩, .live ⟨24754, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨24755, by decide⟩),
  (.live ⟨24756, by decide⟩, .live ⟨24757, by decide⟩),
  (.live ⟨24758, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨24759, by decide⟩),
  (.live ⟨24760, by decide⟩, .live ⟨24761, by decide⟩),
  (.live ⟨24762, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨24763, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨24764, by decide⟩, .live ⟨24765, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,false,true,false], .live ⟨24766, by decide⟩),
  (.live ⟨24767, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨24768, by decide⟩, .live ⟨24769, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨24770, by decide⟩),
  (.live ⟨24771, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨24772, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨24773, by decide⟩),
  (.live ⟨24774, by decide⟩, .live ⟨24775, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨24776, by decide⟩),
  (.live ⟨24777, by decide⟩, .live ⟨24778, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨24779, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨24780, by decide⟩),
  (.live ⟨24781, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨24782, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨24783, by decide⟩, .live ⟨24784, by decide⟩),
  (.live ⟨24785, by decide⟩, .live ⟨24786, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨24787, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨24788, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨24789, by decide⟩, .live ⟨24790, by decide⟩),
  (.live ⟨24791, by decide⟩, .live ⟨24792, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨24793, by decide⟩, .live ⟨24794, by decide⟩),
  (.live ⟨24795, by decide⟩, .live ⟨24796, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true]⟩ [false,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨24797, by decide⟩, .live ⟨24798, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨24799, by decide⟩),
  (.live ⟨24800, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨24801, by decide⟩),
  (.live ⟨24802, by decide⟩, .live ⟨24803, by decide⟩),
  (.live ⟨24804, by decide⟩, .live ⟨24805, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨24806, by decide⟩, .live ⟨24807, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨24808, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨24809, by decide⟩, .live ⟨24810, by decide⟩),
  (.live ⟨24811, by decide⟩, .live ⟨24812, by decide⟩),
  (.live ⟨24813, by decide⟩, .live ⟨24814, by decide⟩),
  (.live ⟨24815, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨24816, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨24817, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,false], .live ⟨24818, by decide⟩),
  (.live ⟨24819, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨24820, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨24821, by decide⟩),
  (.live ⟨24822, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨24823, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨24824, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨24825, by decide⟩, .live ⟨24826, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨24827, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨24828, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨24829, by decide⟩),
  (.live ⟨24830, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨24831, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨24832, by decide⟩),
  (.live ⟨24833, by decide⟩, .live ⟨24834, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨24835, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨24836, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨24837, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨24838, by decide⟩, .live ⟨24839, by decide⟩),
  (.live ⟨24840, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨24841, by decide⟩),
  (.live ⟨24842, by decide⟩, .live ⟨24843, by decide⟩),
  (.live ⟨24844, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨24845, by decide⟩, .live ⟨24846, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨24847, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨24848, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨24849, by decide⟩, .live ⟨24850, by decide⟩),
  (.live ⟨24851, by decide⟩, .live ⟨24852, by decide⟩),
  (.live ⟨24853, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨24854, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨24855, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨24856, by decide⟩, .live ⟨24857, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨24858, by decide⟩),
  (.live ⟨24859, by decide⟩, .live ⟨24860, by decide⟩),
  (.live ⟨24861, by decide⟩, .live ⟨24862, by decide⟩),
  (.live ⟨24863, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨24864, by decide⟩, .live ⟨24865, by decide⟩),
  (.live ⟨24866, by decide⟩, .live ⟨24867, by decide⟩),
  (.live ⟨24868, by decide⟩, .live ⟨24869, by decide⟩),
  (.live ⟨24870, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨24871, by decide⟩),
  (.live ⟨24872, by decide⟩, .live ⟨24873, by decide⟩),
  (.live ⟨24874, by decide⟩, .live ⟨24875, by decide⟩),
  (.live ⟨24876, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨24877, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨24878, by decide⟩),
  (.live ⟨24879, by decide⟩, .live ⟨24880, by decide⟩),
  (.live ⟨24881, by decide⟩, .live ⟨24882, by decide⟩),
  (.live ⟨24883, by decide⟩, .live ⟨24884, by decide⟩),
  (.live ⟨24885, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨24886, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨24887, by decide⟩),
  (.live ⟨24888, by decide⟩, .live ⟨24889, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨24890, by decide⟩),
  (.live ⟨24891, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨24892, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨24893, by decide⟩),
  (.live ⟨24894, by decide⟩, .live ⟨24895, by decide⟩),
  (.live ⟨24896, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 17931) (.missing, .missing)
def part0 : List ℕ := [17931, 17932, 17933, 17934, 17935, 17936, 17937, 17938, 17939, 17940, 17941, 17942, 17943, 17944, 17945, 17946]
def part1 : List ℕ := [17947, 17948, 17949, 17950, 17951, 17952, 17953, 17954, 17955, 17956, 17957, 17958, 17959, 17960, 17961, 17962]
def part2 : List ℕ := [17963, 17964, 17965, 17966, 17967, 17968, 17969, 17970, 17971, 17972, 17973, 17974, 17975, 17976, 17977, 17978]
def part3 : List ℕ := [17979, 17980, 17981, 17982, 17983, 17984, 17985, 17986, 17987, 17988, 17989, 17990, 17991, 17992, 17993, 17994]
def part4 : List ℕ := [17995, 17996, 17997, 17998, 17999, 18000, 18001, 18002, 18003, 18004, 18005, 18006, 18007, 18008, 18009, 18010]
def part5 : List ℕ := [18011, 18012, 18013, 18014, 18015, 18016, 18017, 18018, 18019, 18020, 18021, 18022, 18023, 18024, 18025, 18026]
def part6 : List ℕ := [18027, 18028, 18029, 18030, 18031, 18032, 18033, 18034, 18035, 18036, 18037, 18038, 18039, 18040, 18041, 18042]
def part7 : List ℕ := [18043, 18044, 18045, 18046, 18047, 18048, 18049, 18050, 18051, 18052, 18053, 18054, 18055, 18056, 18057, 18058]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 17931 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 17931 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 17931 18059 := isem_of_all desc 28897 17931 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_17931
