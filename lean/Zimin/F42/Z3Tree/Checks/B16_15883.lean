import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_15883`: parents 15883 … 16010

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 15883 16011` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_15883
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨22232, by decide⟩, .live ⟨22233, by decide⟩),
  (.live ⟨22234, by decide⟩, .live ⟨22235, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false], .live ⟨22236, by decide⟩),
  (.live ⟨22237, by decide⟩, .live ⟨22238, by decide⟩),
  (.live ⟨22239, by decide⟩, .live ⟨22240, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,false,true,true,true,true,false,true,false], .live ⟨22241, by decide⟩),
  (.live ⟨22242, by decide⟩, .live ⟨22243, by decide⟩),
  (.live ⟨22244, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨22245, by decide⟩, .live ⟨22246, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨22247, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨22248, by decide⟩),
  (.live ⟨22249, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨22250, by decide⟩, .live ⟨22251, by decide⟩),
  (.live ⟨22252, by decide⟩, .live ⟨22253, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false], .live ⟨22254, by decide⟩),
  (.live ⟨22255, by decide⟩, .live ⟨22256, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨22257, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,true,true,false,true,false], .live ⟨22258, by decide⟩),
  (.live ⟨22259, by decide⟩, .live ⟨22260, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨22261, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,false,false,false,false,false,true,false], .live ⟨22262, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨22263, by decide⟩),
  (.live ⟨22264, by decide⟩, .live ⟨22265, by decide⟩),
  (.live ⟨22266, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨22267, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨22268, by decide⟩, .live ⟨22269, by decide⟩),
  (.live ⟨22270, by decide⟩, .live ⟨22271, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,false,false,false,false,true,false], .live ⟨22272, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨22273, by decide⟩, .live ⟨22274, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,true,true,true,true,false,false,false,true,false], .live ⟨22275, by decide⟩),
  (.live ⟨22276, by decide⟩, .live ⟨22277, by decide⟩),
  (.live ⟨22278, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨22279, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨22280, by decide⟩, .live ⟨22281, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,true,false,true,false], .live ⟨22282, by decide⟩),
  (.live ⟨22283, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨22284, by decide⟩, .live ⟨22285, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,true,true,false,false,false,false,true,false], .live ⟨22286, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨22287, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨22288, by decide⟩),
  (.live ⟨22289, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨22290, by decide⟩, .live ⟨22291, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false], .live ⟨22292, by decide⟩),
  (.live ⟨22293, by decide⟩, .live ⟨22294, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,false,false,true,false], .live ⟨22295, by decide⟩),
  (.live ⟨22296, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨22297, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨22298, by decide⟩),
  (.live ⟨22299, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨22300, by decide⟩, .live ⟨22301, by decide⟩),
  (.live ⟨22302, by decide⟩, .live ⟨22303, by decide⟩),
  (.live ⟨22304, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨22305, by decide⟩, .live ⟨22306, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨22307, by decide⟩),
  (.live ⟨22308, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨22309, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false], .live ⟨22310, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨22311, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨22312, by decide⟩),
  (.live ⟨22313, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨22314, by decide⟩, .live ⟨22315, by decide⟩),
  (.live ⟨22316, by decide⟩, .live ⟨22317, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨22318, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨22319, by decide⟩),
  (.live ⟨22320, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨22321, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨22322, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨22323, by decide⟩, .live ⟨22324, by decide⟩),
  (.live ⟨22325, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨22326, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨22327, by decide⟩),
  (.live ⟨22328, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨22329, by decide⟩),
  (.live ⟨22330, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨22331, by decide⟩, .live ⟨22332, by decide⟩),
  (.live ⟨22333, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨22334, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨22335, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨22336, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨22337, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨22338, by decide⟩),
  (.live ⟨22339, by decide⟩, .live ⟨22340, by decide⟩),
  (.live ⟨22341, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨22342, by decide⟩, .live ⟨22343, by decide⟩),
  (.live ⟨22344, by decide⟩, .live ⟨22345, by decide⟩),
  (.live ⟨22346, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨22347, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨22348, by decide⟩, .live ⟨22349, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨22350, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨22351, by decide⟩),
  (.live ⟨22352, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨22353, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨22354, by decide⟩, .live ⟨22355, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨22356, by decide⟩),
  (.live ⟨22357, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨22358, by decide⟩, .live ⟨22359, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨22360, by decide⟩),
  (.live ⟨22361, by decide⟩, .live ⟨22362, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨22363, by decide⟩),
  (.live ⟨22364, by decide⟩, .live ⟨22365, by decide⟩),
  (.live ⟨22366, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨22367, by decide⟩, .live ⟨22368, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨22369, by decide⟩),
  (.live ⟨22370, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨22371, by decide⟩, .live ⟨22372, by decide⟩),
  (.live ⟨22373, by decide⟩, .live ⟨22374, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨22375, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨22376, by decide⟩),
  (.live ⟨22377, by decide⟩, .live ⟨22378, by decide⟩),
  (.live ⟨22379, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨22380, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨22381, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨22382, by decide⟩),
  (.live ⟨22383, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨22384, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨22385, by decide⟩),
  (.live ⟨22386, by decide⟩, .live ⟨22387, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨22388, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨22389, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨22390, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 15883) (.missing, .missing)
def part0 : List ℕ := [15883, 15884, 15885, 15886, 15887, 15888, 15889, 15890, 15891, 15892, 15893, 15894, 15895, 15896, 15897, 15898]
def part1 : List ℕ := [15899, 15900, 15901, 15902, 15903, 15904, 15905, 15906, 15907, 15908, 15909, 15910, 15911, 15912, 15913, 15914]
def part2 : List ℕ := [15915, 15916, 15917, 15918, 15919, 15920, 15921, 15922, 15923, 15924, 15925, 15926, 15927, 15928, 15929, 15930]
def part3 : List ℕ := [15931, 15932, 15933, 15934, 15935, 15936, 15937, 15938, 15939, 15940, 15941, 15942, 15943, 15944, 15945, 15946]
def part4 : List ℕ := [15947, 15948, 15949, 15950, 15951, 15952, 15953, 15954, 15955, 15956, 15957, 15958, 15959, 15960, 15961, 15962]
def part5 : List ℕ := [15963, 15964, 15965, 15966, 15967, 15968, 15969, 15970, 15971, 15972, 15973, 15974, 15975, 15976, 15977, 15978]
def part6 : List ℕ := [15979, 15980, 15981, 15982, 15983, 15984, 15985, 15986, 15987, 15988, 15989, 15990, 15991, 15992, 15993, 15994]
def part7 : List ℕ := [15995, 15996, 15997, 15998, 15999, 16000, 16001, 16002, 16003, 16004, 16005, 16006, 16007, 16008, 16009, 16010]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 15883 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 15883 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 15883 16011 := isem_of_all desc 28897 15883 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_15883
