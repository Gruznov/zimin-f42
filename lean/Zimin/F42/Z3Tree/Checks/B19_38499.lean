import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_38499`: parents 38499 … 38626

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 38499 38627` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_38499
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨47293, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨47294, by decide⟩),
  (.live ⟨47295, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨47296, by decide⟩, .live ⟨47297, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨47298, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨47299, by decide⟩),
  (.live ⟨47300, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨47301, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨47302, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨47303, by decide⟩),
  (.live ⟨47304, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨47305, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨47306, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨47307, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨47308, by decide⟩),
  (.live ⟨47309, by decide⟩, .live ⟨47310, by decide⟩),
  (.live ⟨47311, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨47312, by decide⟩, .live ⟨47313, by decide⟩),
  (.live ⟨47314, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨47315, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨47316, by decide⟩, .live ⟨47317, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨47318, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨47319, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨47320, by decide⟩, .live ⟨47321, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨47322, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨47323, by decide⟩, .live ⟨47324, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨47325, by decide⟩),
  (.live ⟨47326, by decide⟩, .live ⟨47327, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨47328, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨47329, by decide⟩),
  (.live ⟨47330, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨47331, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨47332, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨47333, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨47334, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨47335, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨47336, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,true,false,false,true,false], .live ⟨47337, by decide⟩),
  (.live ⟨47338, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨47339, by decide⟩, .live ⟨47340, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨47341, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨47342, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨47343, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨47344, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨47345, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨47346, by decide⟩),
  (.live ⟨47347, by decide⟩, .live ⟨47348, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨47349, by decide⟩),
  (.live ⟨47350, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨47351, by decide⟩),
  (.live ⟨47352, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨47353, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨47354, by decide⟩),
  (.live ⟨47355, by decide⟩, .live ⟨47356, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨47357, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨47358, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨47359, by decide⟩),
  (.live ⟨47360, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨47361, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨47362, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨47363, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨47364, by decide⟩, .live ⟨47365, by decide⟩),
  (.live ⟨47366, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨47367, by decide⟩, .live ⟨47368, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨47369, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨47370, by decide⟩, .live ⟨47371, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨47372, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨47373, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨47374, by decide⟩, .live ⟨47375, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false], .live ⟨47376, by decide⟩),
  (.live ⟨47377, by decide⟩, .live ⟨47378, by decide⟩),
  (.live ⟨47379, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨47380, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨47381, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨47382, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨47383, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨47384, by decide⟩, .live ⟨47385, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨47386, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨47387, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨47388, by decide⟩, .live ⟨47389, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨47390, by decide⟩),
  (.live ⟨47391, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨47392, by decide⟩, .live ⟨47393, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,true,true,true,false,false,true,false], .live ⟨47394, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨47395, by decide⟩),
  (.live ⟨47396, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨47397, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,false,false,true,false], .live ⟨47398, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨47399, by decide⟩),
  (.live ⟨47400, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨47401, by decide⟩, .live ⟨47402, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨47403, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨47404, by decide⟩, .live ⟨47405, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨47406, by decide⟩),
  (.live ⟨47407, by decide⟩, .live ⟨47408, by decide⟩),
  (.live ⟨47409, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨47410, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨47411, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨47412, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨47413, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨47414, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨47415, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨47416, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨47417, by decide⟩, .live ⟨47418, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨47419, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨47420, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 38499) (.missing, .missing)
def part0 : List ℕ := [38499, 38500, 38501, 38502, 38503, 38504, 38505, 38506, 38507, 38508, 38509, 38510, 38511, 38512, 38513, 38514]
def part1 : List ℕ := [38515, 38516, 38517, 38518, 38519, 38520, 38521, 38522, 38523, 38524, 38525, 38526, 38527, 38528, 38529, 38530]
def part2 : List ℕ := [38531, 38532, 38533, 38534, 38535, 38536, 38537, 38538, 38539, 38540, 38541, 38542, 38543, 38544, 38545, 38546]
def part3 : List ℕ := [38547, 38548, 38549, 38550, 38551, 38552, 38553, 38554, 38555, 38556, 38557, 38558, 38559, 38560, 38561, 38562]
def part4 : List ℕ := [38563, 38564, 38565, 38566, 38567, 38568, 38569, 38570, 38571, 38572, 38573, 38574, 38575, 38576, 38577, 38578]
def part5 : List ℕ := [38579, 38580, 38581, 38582, 38583, 38584, 38585, 38586, 38587, 38588, 38589, 38590, 38591, 38592, 38593, 38594]
def part6 : List ℕ := [38595, 38596, 38597, 38598, 38599, 38600, 38601, 38602, 38603, 38604, 38605, 38606, 38607, 38608, 38609, 38610]
def part7 : List ℕ := [38611, 38612, 38613, 38614, 38615, 38616, 38617, 38618, 38619, 38620, 38621, 38622, 38623, 38624, 38625, 38626]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 38499 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 38499 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 38499 38627 := isem_of_all desc 54811 38499 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_38499
