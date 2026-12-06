import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_39011`: parents 39011 … 39138

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 39011 39139` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_39011
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨47805, by decide⟩, .live ⟨47806, by decide⟩),
  (.live ⟨47807, by decide⟩, .live ⟨47808, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨47809, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨47810, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨47811, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨47812, by decide⟩, .live ⟨47813, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨47814, by decide⟩),
  (.live ⟨47815, by decide⟩, .live ⟨47816, by decide⟩),
  (.live ⟨47817, by decide⟩, .live ⟨47818, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨47819, by decide⟩, .live ⟨47820, by decide⟩),
  (.live ⟨47821, by decide⟩, .live ⟨47822, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨47823, by decide⟩, .live ⟨47824, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨47825, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨47826, by decide⟩, .live ⟨47827, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨47828, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨47829, by decide⟩),
  (.live ⟨47830, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨47831, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨47832, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨47833, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨47834, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨47835, by decide⟩, .live ⟨47836, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨47837, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨47838, by decide⟩, .live ⟨47839, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨47840, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨47841, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨47842, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨47843, by decide⟩, .live ⟨47844, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨47845, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨47846, by decide⟩, .live ⟨47847, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨47848, by decide⟩),
  (.live ⟨47849, by decide⟩, .live ⟨47850, by decide⟩),
  (.live ⟨47851, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨47852, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨47853, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨47854, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨47855, by decide⟩, .live ⟨47856, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨47857, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨47858, by decide⟩),
  (.live ⟨47859, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨47860, by decide⟩, .live ⟨47861, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨47862, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨47863, by decide⟩),
  (.live ⟨47864, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨47865, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨47866, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨47867, by decide⟩),
  (.live ⟨47868, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨47869, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨47870, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨47871, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨47872, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨47873, by decide⟩, .live ⟨47874, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨47875, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨47876, by decide⟩, .live ⟨47877, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨47878, by decide⟩),
  (.live ⟨47879, by decide⟩, .live ⟨47880, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨47881, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨47882, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨47883, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨47884, by decide⟩),
  (.live ⟨47885, by decide⟩, .live ⟨47886, by decide⟩),
  (.live ⟨47887, by decide⟩, .live ⟨47888, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨47889, by decide⟩),
  (.live ⟨47890, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨47891, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨47892, by decide⟩),
  (.live ⟨47893, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨47894, by decide⟩, .live ⟨47895, by decide⟩),
  (.live ⟨47896, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨47897, by decide⟩, .live ⟨47898, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨47899, by decide⟩),
  (.live ⟨47900, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨47901, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨47902, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨47903, by decide⟩, .live ⟨47904, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨47905, by decide⟩),
  (.live ⟨47906, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨47907, by decide⟩, .live ⟨47908, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨47909, by decide⟩),
  (.live ⟨47910, by decide⟩, .live ⟨47911, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨47912, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨47913, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨47914, by decide⟩, .live ⟨47915, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨47916, by decide⟩),
  (.live ⟨47917, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨47918, by decide⟩, .live ⟨47919, by decide⟩),
  (.live ⟨47920, by decide⟩, .live ⟨47921, by decide⟩),
  (.live ⟨47922, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨47923, by decide⟩, .live ⟨47924, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨47925, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨47926, by decide⟩, .live ⟨47927, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨47928, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨47929, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨47930, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 39011) (.missing, .missing)
def part0 : List ℕ := [39011, 39012, 39013, 39014, 39015, 39016, 39017, 39018, 39019, 39020, 39021, 39022, 39023, 39024, 39025, 39026]
def part1 : List ℕ := [39027, 39028, 39029, 39030, 39031, 39032, 39033, 39034, 39035, 39036, 39037, 39038, 39039, 39040, 39041, 39042]
def part2 : List ℕ := [39043, 39044, 39045, 39046, 39047, 39048, 39049, 39050, 39051, 39052, 39053, 39054, 39055, 39056, 39057, 39058]
def part3 : List ℕ := [39059, 39060, 39061, 39062, 39063, 39064, 39065, 39066, 39067, 39068, 39069, 39070, 39071, 39072, 39073, 39074]
def part4 : List ℕ := [39075, 39076, 39077, 39078, 39079, 39080, 39081, 39082, 39083, 39084, 39085, 39086, 39087, 39088, 39089, 39090]
def part5 : List ℕ := [39091, 39092, 39093, 39094, 39095, 39096, 39097, 39098, 39099, 39100, 39101, 39102, 39103, 39104, 39105, 39106]
def part6 : List ℕ := [39107, 39108, 39109, 39110, 39111, 39112, 39113, 39114, 39115, 39116, 39117, 39118, 39119, 39120, 39121, 39122]
def part7 : List ℕ := [39123, 39124, 39125, 39126, 39127, 39128, 39129, 39130, 39131, 39132, 39133, 39134, 39135, 39136, 39137, 39138]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 39011 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 39011 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 39011 39139 := isem_of_all desc 54811 39011 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_39011
