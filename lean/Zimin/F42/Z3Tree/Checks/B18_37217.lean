import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_37217`: parents 37217 … 37344

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 37217 37345` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_37217
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨46079, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨46080, by decide⟩, .live ⟨46081, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨46082, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨46083, by decide⟩),
  (.live ⟨46084, by decide⟩, .live ⟨46085, by decide⟩),
  (.live ⟨46086, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨46087, by decide⟩, .live ⟨46088, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨46089, by decide⟩, .live ⟨46090, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨46091, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨46092, by decide⟩, .live ⟨46093, by decide⟩),
  (.live ⟨46094, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨46095, by decide⟩),
  (.live ⟨46096, by decide⟩, .live ⟨46097, by decide⟩),
  (.live ⟨46098, by decide⟩, .live ⟨46099, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨46100, by decide⟩),
  (.live ⟨46101, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨46102, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨46103, by decide⟩),
  (.live ⟨46104, by decide⟩, .live ⟨46105, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨46106, by decide⟩),
  (.live ⟨46107, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨46108, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨46109, by decide⟩),
  (.live ⟨46110, by decide⟩, .live ⟨46111, by decide⟩),
  (.live ⟨46112, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨46113, by decide⟩),
  (.live ⟨46114, by decide⟩, .live ⟨46115, by decide⟩),
  (.live ⟨46116, by decide⟩, .live ⟨46117, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨46118, by decide⟩),
  (.live ⟨46119, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨46120, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨46121, by decide⟩),
  (.live ⟨46122, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,false,false,true,true,true]),
  (.live ⟨46123, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨46124, by decide⟩),
  (.live ⟨46125, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨46126, by decide⟩),
  (.live ⟨46127, by decide⟩, .live ⟨46128, by decide⟩),
  (.live ⟨46129, by decide⟩, .live ⟨46130, by decide⟩),
  (.live ⟨46131, by decide⟩, .live ⟨46132, by decide⟩),
  (.live ⟨46133, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨46134, by decide⟩),
  (.live ⟨46135, by decide⟩, .live ⟨46136, by decide⟩),
  (.live ⟨46137, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨46138, by decide⟩, .live ⟨46139, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨46140, by decide⟩),
  (.live ⟨46141, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨46142, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨46143, by decide⟩),
  (.live ⟨46144, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨46145, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨46146, by decide⟩, .live ⟨46147, by decide⟩),
  (.live ⟨46148, by decide⟩, .live ⟨46149, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨46150, by decide⟩),
  (.live ⟨46151, by decide⟩, .live ⟨46152, by decide⟩),
  (.live ⟨46153, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨46154, by decide⟩),
  (.live ⟨46155, by decide⟩, .live ⟨46156, by decide⟩),
  (.live ⟨46157, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨46158, by decide⟩, .live ⟨46159, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨46160, by decide⟩),
  (.live ⟨46161, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨46162, by decide⟩, .live ⟨46163, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨46164, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨46165, by decide⟩),
  (.live ⟨46166, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨46167, by decide⟩),
  (.live ⟨46168, by decide⟩, .live ⟨46169, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨46170, by decide⟩),
  (.live ⟨46171, by decide⟩, .live ⟨46172, by decide⟩),
  (.live ⟨46173, by decide⟩, .live ⟨46174, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨46175, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨46176, by decide⟩),
  (.live ⟨46177, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨46178, by decide⟩),
  (.live ⟨46179, by decide⟩, .live ⟨46180, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,false], .live ⟨46181, by decide⟩),
  (.live ⟨46182, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨46183, by decide⟩, .live ⟨46184, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨46185, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨46186, by decide⟩),
  (.live ⟨46187, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨46188, by decide⟩, .live ⟨46189, by decide⟩),
  (.live ⟨46190, by decide⟩, .live ⟨46191, by decide⟩),
  (.live ⟨46192, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨46193, by decide⟩, .live ⟨46194, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨46195, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨46196, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨46197, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨46198, by decide⟩),
  (.live ⟨46199, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨46200, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨46201, by decide⟩, .live ⟨46202, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨46203, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨46204, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨46205, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨46206, by decide⟩, .live ⟨46207, by decide⟩),
  (.live ⟨46208, by decide⟩, .live ⟨46209, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨46210, by decide⟩, .live ⟨46211, by decide⟩),
  (.live ⟨46212, by decide⟩, .live ⟨46213, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨46214, by decide⟩),
  (.live ⟨46215, by decide⟩, .live ⟨46216, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨46217, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 37217) (.missing, .missing)
def part0 : List ℕ := [37217, 37218, 37219, 37220, 37221, 37222, 37223, 37224, 37225, 37226, 37227, 37228, 37229, 37230, 37231, 37232]
def part1 : List ℕ := [37233, 37234, 37235, 37236, 37237, 37238, 37239, 37240, 37241, 37242, 37243, 37244, 37245, 37246, 37247, 37248]
def part2 : List ℕ := [37249, 37250, 37251, 37252, 37253, 37254, 37255, 37256, 37257, 37258, 37259, 37260, 37261, 37262, 37263, 37264]
def part3 : List ℕ := [37265, 37266, 37267, 37268, 37269, 37270, 37271, 37272, 37273, 37274, 37275, 37276, 37277, 37278, 37279, 37280]
def part4 : List ℕ := [37281, 37282, 37283, 37284, 37285, 37286, 37287, 37288, 37289, 37290, 37291, 37292, 37293, 37294, 37295, 37296]
def part5 : List ℕ := [37297, 37298, 37299, 37300, 37301, 37302, 37303, 37304, 37305, 37306, 37307, 37308, 37309, 37310, 37311, 37312]
def part6 : List ℕ := [37313, 37314, 37315, 37316, 37317, 37318, 37319, 37320, 37321, 37322, 37323, 37324, 37325, 37326, 37327, 37328]
def part7 : List ℕ := [37329, 37330, 37331, 37332, 37333, 37334, 37335, 37336, 37337, 37338, 37339, 37340, 37341, 37342, 37343, 37344]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 37217 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 37217 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 37217 37345 := isem_of_all desc 46291 37217 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_37217
