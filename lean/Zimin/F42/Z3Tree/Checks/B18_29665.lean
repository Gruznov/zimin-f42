import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_29665`: parents 29665 … 29792

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 29665 29793` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_29665
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨38148, by decide⟩, .live ⟨38149, by decide⟩),
  (.live ⟨38150, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨38151, by decide⟩, .live ⟨38152, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,false,false,false], .live ⟨38153, by decide⟩),
  (.live ⟨38154, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨38155, by decide⟩, .live ⟨38156, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false], .live ⟨38157, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .live ⟨38158, by decide⟩),
  (.live ⟨38159, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨38160, by decide⟩, .live ⟨38161, by decide⟩),
  (.live ⟨38162, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨38163, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨38164, by decide⟩),
  (.live ⟨38165, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨38166, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨38167, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨38168, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false], .live ⟨38169, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,true,true,false,false,true,false], .live ⟨38170, by decide⟩),
  (.live ⟨38171, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨38172, by decide⟩, .live ⟨38173, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .live ⟨38174, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨38175, by decide⟩),
  (.live ⟨38176, by decide⟩, .live ⟨38177, by decide⟩),
  (.live ⟨38178, by decide⟩, .live ⟨38179, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨38180, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨38181, by decide⟩, .live ⟨38182, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨38183, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨38184, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨38185, by decide⟩, .live ⟨38186, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false], .live ⟨38187, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,false], .live ⟨38188, by decide⟩),
  (.live ⟨38189, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨38190, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨38191, by decide⟩),
  (.live ⟨38192, by decide⟩, .live ⟨38193, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,true,true,false,true,false], .live ⟨38194, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,true,false,false,false], .live ⟨38195, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false], .live ⟨38196, by decide⟩),
  (.live ⟨38197, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨38198, by decide⟩, .live ⟨38199, by decide⟩),
  (.live ⟨38200, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨38201, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨38202, by decide⟩),
  (.live ⟨38203, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨38204, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨38205, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨38206, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false], .live ⟨38207, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,true,true,false,false,true,false], .live ⟨38208, by decide⟩),
  (.live ⟨38209, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨38210, by decide⟩, .live ⟨38211, by decide⟩),
  (.live ⟨38212, by decide⟩, .live ⟨38213, by decide⟩),
  (.live ⟨38214, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,true,false], .live ⟨38215, by decide⟩),
  (.live ⟨38216, by decide⟩, .live ⟨38217, by decide⟩),
  (.live ⟨38218, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false], .live ⟨38219, by decide⟩),
  (.live ⟨38220, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨38221, by decide⟩, .live ⟨38222, by decide⟩),
  (.live ⟨38223, by decide⟩, .live ⟨38224, by decide⟩),
  (.live ⟨38225, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,true,false], .live ⟨38226, by decide⟩),
  (.live ⟨38227, by decide⟩, .live ⟨38228, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨38229, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨38230, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨38231, by decide⟩, .live ⟨38232, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨38233, by decide⟩),
  (.live ⟨38234, by decide⟩, .live ⟨38235, by decide⟩),
  (.live ⟨38236, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨38237, by decide⟩),
  (.live ⟨38238, by decide⟩, .live ⟨38239, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨38240, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨38241, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨38242, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨38243, by decide⟩),
  (.live ⟨38244, by decide⟩, .live ⟨38245, by decide⟩),
  (.live ⟨38246, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨38247, by decide⟩),
  (.live ⟨38248, by decide⟩, .live ⟨38249, by decide⟩),
  (.live ⟨38250, by decide⟩, .live ⟨38251, by decide⟩),
  (.live ⟨38252, by decide⟩, .live ⟨38253, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,true,true,true,false,true,false], .live ⟨38254, by decide⟩),
  (.live ⟨38255, by decide⟩, .live ⟨38256, by decide⟩),
  (.live ⟨38257, by decide⟩, .live ⟨38258, by decide⟩),
  (.live ⟨38259, by decide⟩, .live ⟨38260, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨38261, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨38262, by decide⟩),
  (.live ⟨38263, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨38264, by decide⟩, .live ⟨38265, by decide⟩),
  (.live ⟨38266, by decide⟩, .live ⟨38267, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,true,false], .live ⟨38268, by decide⟩),
  (.live ⟨38269, by decide⟩, .live ⟨38270, by decide⟩),
  (.live ⟨38271, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨38272, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨38273, by decide⟩),
  (.live ⟨38274, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨38275, by decide⟩, .live ⟨38276, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,true,true,false,true,false], .live ⟨38277, by decide⟩),
  (.live ⟨38278, by decide⟩, .live ⟨38279, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,true,false], .live ⟨38280, by decide⟩),
  (.live ⟨38281, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨38282, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨38283, by decide⟩),
  (.live ⟨38284, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨38285, by decide⟩, .live ⟨38286, by decide⟩),
  (.live ⟨38287, by decide⟩, .live ⟨38288, by decide⟩),
  (.live ⟨38289, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨38290, by decide⟩, .live ⟨38291, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨38292, by decide⟩),
  (.live ⟨38293, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 29665) (.missing, .missing)
def part0 : List ℕ := [29665, 29666, 29667, 29668, 29669, 29670, 29671, 29672, 29673, 29674, 29675, 29676, 29677, 29678, 29679, 29680]
def part1 : List ℕ := [29681, 29682, 29683, 29684, 29685, 29686, 29687, 29688, 29689, 29690, 29691, 29692, 29693, 29694, 29695, 29696]
def part2 : List ℕ := [29697, 29698, 29699, 29700, 29701, 29702, 29703, 29704, 29705, 29706, 29707, 29708, 29709, 29710, 29711, 29712]
def part3 : List ℕ := [29713, 29714, 29715, 29716, 29717, 29718, 29719, 29720, 29721, 29722, 29723, 29724, 29725, 29726, 29727, 29728]
def part4 : List ℕ := [29729, 29730, 29731, 29732, 29733, 29734, 29735, 29736, 29737, 29738, 29739, 29740, 29741, 29742, 29743, 29744]
def part5 : List ℕ := [29745, 29746, 29747, 29748, 29749, 29750, 29751, 29752, 29753, 29754, 29755, 29756, 29757, 29758, 29759, 29760]
def part6 : List ℕ := [29761, 29762, 29763, 29764, 29765, 29766, 29767, 29768, 29769, 29770, 29771, 29772, 29773, 29774, 29775, 29776]
def part7 : List ℕ := [29777, 29778, 29779, 29780, 29781, 29782, 29783, 29784, 29785, 29786, 29787, 29788, 29789, 29790, 29791, 29792]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 29665 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 29665 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 29665 29793 := isem_of_all desc 46291 29665 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_29665
