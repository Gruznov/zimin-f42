import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_31457`: parents 31457 … 31584

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 31457 31585` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_31457
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨40122, by decide⟩, .live ⟨40123, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false], .live ⟨40124, by decide⟩),
  (.live ⟨40125, by decide⟩, .live ⟨40126, by decide⟩),
  (.live ⟨40127, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40128, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨40129, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨40130, by decide⟩),
  (.live ⟨40131, by decide⟩, .live ⟨40132, by decide⟩),
  (.live ⟨40133, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨40134, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨40135, by decide⟩, .live ⟨40136, by decide⟩),
  (.live ⟨40137, by decide⟩, .live ⟨40138, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,false,true,false], .live ⟨40139, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨40140, by decide⟩, .live ⟨40141, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,true,false], .live ⟨40142, by decide⟩),
  (.live ⟨40143, by decide⟩, .live ⟨40144, by decide⟩),
  (.live ⟨40145, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨40146, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨40147, by decide⟩, .live ⟨40148, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨40149, by decide⟩),
  (.live ⟨40150, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨40151, by decide⟩, .live ⟨40152, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨40153, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨40154, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨40155, by decide⟩),
  (.live ⟨40156, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨40157, by decide⟩, .live ⟨40158, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false], .live ⟨40159, by decide⟩),
  (.live ⟨40160, by decide⟩, .live ⟨40161, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,true,false], .live ⟨40162, by decide⟩),
  (.live ⟨40163, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40164, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨40165, by decide⟩),
  (.live ⟨40166, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨40167, by decide⟩, .live ⟨40168, by decide⟩),
  (.live ⟨40169, by decide⟩, .live ⟨40170, by decide⟩),
  (.live ⟨40171, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨40172, by decide⟩, .live ⟨40173, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨40174, by decide⟩),
  (.live ⟨40175, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨40176, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨40177, by decide⟩),
  (.live ⟨40178, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨40179, by decide⟩, .live ⟨40180, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨40181, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨40182, by decide⟩, .live ⟨40183, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨40184, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨40185, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨40186, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨40187, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨40188, by decide⟩),
  (.live ⟨40189, by decide⟩, .live ⟨40190, by decide⟩),
  (.live ⟨40191, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨40192, by decide⟩, .live ⟨40193, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40194, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨40195, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨40196, by decide⟩, .live ⟨40197, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨40198, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨40199, by decide⟩, .live ⟨40200, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨40201, by decide⟩),
  (.live ⟨40202, by decide⟩, .live ⟨40203, by decide⟩),
  (.live ⟨40204, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨40205, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨40206, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,false,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨40207, by decide⟩),
  (.live ⟨40208, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨40209, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true,true,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40210, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨40211, by decide⟩),
  (.live ⟨40212, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨40213, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false,false,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨40214, by decide⟩),
  (.live ⟨40215, by decide⟩, .live ⟨40216, by decide⟩),
  (.live ⟨40217, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨40218, by decide⟩),
  (.live ⟨40219, by decide⟩, .live ⟨40220, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨40221, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨40222, by decide⟩),
  (.live ⟨40223, by decide⟩, .live ⟨40224, by decide⟩),
  (.live ⟨40225, by decide⟩, .live ⟨40226, by decide⟩),
  (.live ⟨40227, by decide⟩, .live ⟨40228, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true,false], .live ⟨40229, by decide⟩),
  (.live ⟨40230, by decide⟩, .live ⟨40231, by decide⟩),
  (.live ⟨40232, by decide⟩, .live ⟨40233, by decide⟩),
  (.live ⟨40234, by decide⟩, .live ⟨40235, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false,true,false], .live ⟨40236, by decide⟩),
  (.live ⟨40237, by decide⟩, .live ⟨40238, by decide⟩),
  (.live ⟨40239, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨40240, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨40241, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨40242, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨40243, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨40244, by decide⟩, .live ⟨40245, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨40246, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨40247, by decide⟩, .live ⟨40248, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨40249, by decide⟩),
  (.live ⟨40250, by decide⟩, .live ⟨40251, by decide⟩),
  (.live ⟨40252, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨40253, by decide⟩, .live ⟨40254, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨40255, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨40256, by decide⟩, .live ⟨40257, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 31457) (.missing, .missing)
def part0 : List ℕ := [31457, 31458, 31459, 31460, 31461, 31462, 31463, 31464, 31465, 31466, 31467, 31468, 31469, 31470, 31471, 31472]
def part1 : List ℕ := [31473, 31474, 31475, 31476, 31477, 31478, 31479, 31480, 31481, 31482, 31483, 31484, 31485, 31486, 31487, 31488]
def part2 : List ℕ := [31489, 31490, 31491, 31492, 31493, 31494, 31495, 31496, 31497, 31498, 31499, 31500, 31501, 31502, 31503, 31504]
def part3 : List ℕ := [31505, 31506, 31507, 31508, 31509, 31510, 31511, 31512, 31513, 31514, 31515, 31516, 31517, 31518, 31519, 31520]
def part4 : List ℕ := [31521, 31522, 31523, 31524, 31525, 31526, 31527, 31528, 31529, 31530, 31531, 31532, 31533, 31534, 31535, 31536]
def part5 : List ℕ := [31537, 31538, 31539, 31540, 31541, 31542, 31543, 31544, 31545, 31546, 31547, 31548, 31549, 31550, 31551, 31552]
def part6 : List ℕ := [31553, 31554, 31555, 31556, 31557, 31558, 31559, 31560, 31561, 31562, 31563, 31564, 31565, 31566, 31567, 31568]
def part7 : List ℕ := [31569, 31570, 31571, 31572, 31573, 31574, 31575, 31576, 31577, 31578, 31579, 31580, 31581, 31582, 31583, 31584]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 31457 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 31457 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 31457 31585 := isem_of_all desc 46291 31457 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_31457
