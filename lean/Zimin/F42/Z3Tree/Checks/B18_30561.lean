import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_30561`: parents 30561 … 30688

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 30561 30689` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_30561
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨39129, by decide⟩),
  (.live ⟨39130, by decide⟩, .live ⟨39131, by decide⟩),
  (.live ⟨39132, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨39133, by decide⟩, .live ⟨39134, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨39135, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨39136, by decide⟩, .live ⟨39137, by decide⟩),
  (.live ⟨39138, by decide⟩, .live ⟨39139, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨39140, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .live ⟨39141, by decide⟩),
  (.live ⟨39142, by decide⟩, .live ⟨39143, by decide⟩),
  (.live ⟨39144, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨39145, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨39146, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨39147, by decide⟩),
  (.live ⟨39148, by decide⟩, .live ⟨39149, by decide⟩),
  (.live ⟨39150, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨39151, by decide⟩, .live ⟨39152, by decide⟩),
  (.live ⟨39153, by decide⟩, .live ⟨39154, by decide⟩),
  (.live ⟨39155, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨39156, by decide⟩, .live ⟨39157, by decide⟩),
  (.live ⟨39158, by decide⟩, .live ⟨39159, by decide⟩),
  (.live ⟨39160, by decide⟩, .live ⟨39161, by decide⟩),
  (.live ⟨39162, by decide⟩, .live ⟨39163, by decide⟩),
  (.live ⟨39164, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨39165, by decide⟩, .live ⟨39166, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨39167, by decide⟩),
  (.live ⟨39168, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨39169, by decide⟩, .live ⟨39170, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,false], .live ⟨39171, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨39172, by decide⟩),
  (.live ⟨39173, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨39174, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨39175, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨39176, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,false,true,true,false], .live ⟨39177, by decide⟩),
  (.live ⟨39178, by decide⟩, .live ⟨39179, by decide⟩),
  (.live ⟨39180, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨39181, by decide⟩, .live ⟨39182, by decide⟩),
  (.live ⟨39183, by decide⟩, .live ⟨39184, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨39185, by decide⟩),
  (.live ⟨39186, by decide⟩, .live ⟨39187, by decide⟩),
  (.live ⟨39188, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨39189, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨39190, by decide⟩, .live ⟨39191, by decide⟩),
  (.live ⟨39192, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨39193, by decide⟩),
  (.live ⟨39194, by decide⟩, .live ⟨39195, by decide⟩),
  (.live ⟨39196, by decide⟩, .live ⟨39197, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨39198, by decide⟩),
  (.live ⟨39199, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨39200, by decide⟩),
  (.live ⟨39201, by decide⟩, .live ⟨39202, by decide⟩),
  (.live ⟨39203, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨39204, by decide⟩),
  (.live ⟨39205, by decide⟩, .live ⟨39206, by decide⟩),
  (.live ⟨39207, by decide⟩, .live ⟨39208, by decide⟩),
  (.live ⟨39209, by decide⟩, .live ⟨39210, by decide⟩),
  (.live ⟨39211, by decide⟩, .live ⟨39212, by decide⟩),
  (.live ⟨39213, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨39214, by decide⟩, .live ⟨39215, by decide⟩),
  (.live ⟨39216, by decide⟩, .live ⟨39217, by decide⟩),
  (.live ⟨39218, by decide⟩, .live ⟨39219, by decide⟩),
  (.live ⟨39220, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨39221, by decide⟩, .live ⟨39222, by decide⟩),
  (.live ⟨39223, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨39224, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨39225, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨39226, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨39227, by decide⟩, .live ⟨39228, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨39229, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨39230, by decide⟩),
  (.live ⟨39231, by decide⟩, .live ⟨39232, by decide⟩),
  (.live ⟨39233, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨39234, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨39235, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨39236, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨39237, by decide⟩, .live ⟨39238, by decide⟩),
  (.live ⟨39239, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨39240, by decide⟩),
  (.live ⟨39241, by decide⟩, .live ⟨39242, by decide⟩),
  (.live ⟨39243, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨39244, by decide⟩, .live ⟨39245, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨39246, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨39247, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨39248, by decide⟩, .live ⟨39249, by decide⟩),
  (.live ⟨39250, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨39251, by decide⟩),
  (.live ⟨39252, by decide⟩, .live ⟨39253, by decide⟩),
  (.live ⟨39254, by decide⟩, .live ⟨39255, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨39256, by decide⟩),
  (.live ⟨39257, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨39258, by decide⟩),
  (.live ⟨39259, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨39260, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨39261, by decide⟩),
  (.live ⟨39262, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,false,false,true,true,true]),
  (.live ⟨39263, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨39264, by decide⟩),
  (.live ⟨39265, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨39266, by decide⟩),
  (.live ⟨39267, by decide⟩, .live ⟨39268, by decide⟩),
  (.live ⟨39269, by decide⟩, .live ⟨39270, by decide⟩),
  (.live ⟨39271, by decide⟩, .live ⟨39272, by decide⟩),
  (.live ⟨39273, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨39274, by decide⟩),
  (.live ⟨39275, by decide⟩, .live ⟨39276, by decide⟩),
  (.live ⟨39277, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨39278, by decide⟩, .live ⟨39279, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨39280, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 30561) (.missing, .missing)
def part0 : List ℕ := [30561, 30562, 30563, 30564, 30565, 30566, 30567, 30568, 30569, 30570, 30571, 30572, 30573, 30574, 30575, 30576]
def part1 : List ℕ := [30577, 30578, 30579, 30580, 30581, 30582, 30583, 30584, 30585, 30586, 30587, 30588, 30589, 30590, 30591, 30592]
def part2 : List ℕ := [30593, 30594, 30595, 30596, 30597, 30598, 30599, 30600, 30601, 30602, 30603, 30604, 30605, 30606, 30607, 30608]
def part3 : List ℕ := [30609, 30610, 30611, 30612, 30613, 30614, 30615, 30616, 30617, 30618, 30619, 30620, 30621, 30622, 30623, 30624]
def part4 : List ℕ := [30625, 30626, 30627, 30628, 30629, 30630, 30631, 30632, 30633, 30634, 30635, 30636, 30637, 30638, 30639, 30640]
def part5 : List ℕ := [30641, 30642, 30643, 30644, 30645, 30646, 30647, 30648, 30649, 30650, 30651, 30652, 30653, 30654, 30655, 30656]
def part6 : List ℕ := [30657, 30658, 30659, 30660, 30661, 30662, 30663, 30664, 30665, 30666, 30667, 30668, 30669, 30670, 30671, 30672]
def part7 : List ℕ := [30673, 30674, 30675, 30676, 30677, 30678, 30679, 30680, 30681, 30682, 30683, 30684, 30685, 30686, 30687, 30688]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 30561 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 30561 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 30561 30689 := isem_of_all desc 46291 30561 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_30561
