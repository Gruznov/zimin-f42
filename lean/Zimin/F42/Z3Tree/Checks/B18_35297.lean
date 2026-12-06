import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_35297`: parents 35297 … 35424

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 35297 35425` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_35297
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨44089, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨44090, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨44091, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨44092, by decide⟩),
  (.live ⟨44093, by decide⟩, .live ⟨44094, by decide⟩),
  (.live ⟨44095, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨44096, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨44097, by decide⟩, .live ⟨44098, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨44099, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨44100, by decide⟩),
  (.live ⟨44101, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨44102, by decide⟩, .live ⟨44103, by decide⟩),
  (.live ⟨44104, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨44105, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨44106, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false], .live ⟨44107, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨44108, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨44109, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨44110, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨44111, by decide⟩, .live ⟨44112, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨44113, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨44114, by decide⟩),
  (.live ⟨44115, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨44116, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨44117, by decide⟩),
  (.live ⟨44118, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨44119, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨44120, by decide⟩, .live ⟨44121, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨44122, by decide⟩),
  (.live ⟨44123, by decide⟩, .live ⟨44124, by decide⟩),
  (.live ⟨44125, by decide⟩, .live ⟨44126, by decide⟩),
  (.live ⟨44127, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨44128, by decide⟩, .live ⟨44129, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨44130, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨44131, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨44132, by decide⟩, .live ⟨44133, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨44134, by decide⟩),
  (.live ⟨44135, by decide⟩, .live ⟨44136, by decide⟩),
  (.live ⟨44137, by decide⟩, .live ⟨44138, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨44139, by decide⟩, .live ⟨44140, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨44141, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨44142, by decide⟩, .live ⟨44143, by decide⟩),
  (.live ⟨44144, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨44145, by decide⟩, .live ⟨44146, by decide⟩),
  (.live ⟨44147, by decide⟩, .live ⟨44148, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨44149, by decide⟩, .live ⟨44150, by decide⟩),
  (.live ⟨44151, by decide⟩, .live ⟨44152, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨44153, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨44154, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨44155, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨44156, by decide⟩, .live ⟨44157, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,false]⟩ [false,true,true,false,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨44158, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,true,true,true,true,false,false,false], .live ⟨44159, by decide⟩),
  (.live ⟨44160, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨44161, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨44162, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨44163, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨44164, by decide⟩, .live ⟨44165, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,true,false,false,false], .live ⟨44166, by decide⟩),
  (.live ⟨44167, by decide⟩, .live ⟨44168, by decide⟩),
  (.live ⟨44169, by decide⟩, .live ⟨44170, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .live ⟨44171, by decide⟩),
  (.live ⟨44172, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨44173, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨44174, by decide⟩, .live ⟨44175, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,false], .live ⟨44176, by decide⟩),
  (.live ⟨44177, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨44178, by decide⟩, .live ⟨44179, by decide⟩),
  (.live ⟨44180, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨44181, by decide⟩),
  (.live ⟨44182, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨44183, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨44184, by decide⟩, .live ⟨44185, by decide⟩),
  (.live ⟨44186, by decide⟩, .live ⟨44187, by decide⟩),
  (.live ⟨44188, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨44189, by decide⟩, .live ⟨44190, by decide⟩),
  (.live ⟨44191, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨44192, by decide⟩),
  (.live ⟨44193, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨44194, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨44195, by decide⟩, .live ⟨44196, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨44197, by decide⟩),
  (.live ⟨44198, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨44199, by decide⟩, .live ⟨44200, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨44201, by decide⟩),
  (.live ⟨44202, by decide⟩, .live ⟨44203, by decide⟩),
  (.live ⟨44204, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨44205, by decide⟩),
  (.live ⟨44206, by decide⟩, .live ⟨44207, by decide⟩),
  (.live ⟨44208, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨44209, by decide⟩, .live ⟨44210, by decide⟩),
  (.live ⟨44211, by decide⟩, .live ⟨44212, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨44213, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨44214, by decide⟩),
  (.live ⟨44215, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨44216, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨44217, by decide⟩),
  (.live ⟨44218, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨44219, by decide⟩, .live ⟨44220, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨44221, by decide⟩),
  (.live ⟨44222, by decide⟩, .live ⟨44223, by decide⟩),
  (.live ⟨44224, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨44225, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 35297) (.missing, .missing)
def part0 : List ℕ := [35297, 35298, 35299, 35300, 35301, 35302, 35303, 35304, 35305, 35306, 35307, 35308, 35309, 35310, 35311, 35312]
def part1 : List ℕ := [35313, 35314, 35315, 35316, 35317, 35318, 35319, 35320, 35321, 35322, 35323, 35324, 35325, 35326, 35327, 35328]
def part2 : List ℕ := [35329, 35330, 35331, 35332, 35333, 35334, 35335, 35336, 35337, 35338, 35339, 35340, 35341, 35342, 35343, 35344]
def part3 : List ℕ := [35345, 35346, 35347, 35348, 35349, 35350, 35351, 35352, 35353, 35354, 35355, 35356, 35357, 35358, 35359, 35360]
def part4 : List ℕ := [35361, 35362, 35363, 35364, 35365, 35366, 35367, 35368, 35369, 35370, 35371, 35372, 35373, 35374, 35375, 35376]
def part5 : List ℕ := [35377, 35378, 35379, 35380, 35381, 35382, 35383, 35384, 35385, 35386, 35387, 35388, 35389, 35390, 35391, 35392]
def part6 : List ℕ := [35393, 35394, 35395, 35396, 35397, 35398, 35399, 35400, 35401, 35402, 35403, 35404, 35405, 35406, 35407, 35408]
def part7 : List ℕ := [35409, 35410, 35411, 35412, 35413, 35414, 35415, 35416, 35417, 35418, 35419, 35420, 35421, 35422, 35423, 35424]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 35297 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 35297 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 35297 35425 := isem_of_all desc 46291 35297 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_35297
