import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_36449`: parents 36449 … 36576

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 36449 36577` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_36449
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨45336, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨45337, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45338, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨45339, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .live ⟨45340, by decide⟩),
  (.live ⟨45341, by decide⟩, .live ⟨45342, by decide⟩),
  (.live ⟨45343, by decide⟩, .live ⟨45344, by decide⟩),
  (.live ⟨45345, by decide⟩, .live ⟨45346, by decide⟩),
  (.live ⟨45347, by decide⟩, .live ⟨45348, by decide⟩),
  (.live ⟨45349, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨45350, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨45351, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨45352, by decide⟩, .live ⟨45353, by decide⟩),
  (.live ⟨45354, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45355, by decide⟩),
  (.live ⟨45356, by decide⟩, .live ⟨45357, by decide⟩),
  (.live ⟨45358, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨45359, by decide⟩, .live ⟨45360, by decide⟩),
  (.live ⟨45361, by decide⟩, .live ⟨45362, by decide⟩),
  (.live ⟨45363, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨45364, by decide⟩),
  (.live ⟨45365, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨45366, by decide⟩, .live ⟨45367, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨45368, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨45369, by decide⟩),
  (.live ⟨45370, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨45371, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨45372, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨45373, by decide⟩),
  (.live ⟨45374, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨45375, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨45376, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨45377, by decide⟩),
  (.live ⟨45378, by decide⟩, .live ⟨45379, by decide⟩),
  (.live ⟨45380, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨45381, by decide⟩, .live ⟨45382, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨45383, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨45384, by decide⟩, .live ⟨45385, by decide⟩),
  (.live ⟨45386, by decide⟩, .live ⟨45387, by decide⟩),
  (.live ⟨45388, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨45389, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨45390, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45391, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨45392, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨45393, by decide⟩, .live ⟨45394, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨45395, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨45396, by decide⟩, .live ⟨45397, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨45398, by decide⟩),
  (.live ⟨45399, by decide⟩, .live ⟨45400, by decide⟩),
  (.live ⟨45401, by decide⟩, .live ⟨45402, by decide⟩),
  (.live ⟨45403, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨45404, by decide⟩, .live ⟨45405, by decide⟩),
  (.live ⟨45406, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,true,false], .live ⟨45407, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨45408, by decide⟩),
  (.live ⟨45409, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨45410, by decide⟩, .live ⟨45411, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨45412, by decide⟩),
  (.live ⟨45413, by decide⟩, .live ⟨45414, by decide⟩),
  (.live ⟨45415, by decide⟩, .live ⟨45416, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨45417, by decide⟩),
  (.live ⟨45418, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨45419, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨45420, by decide⟩),
  (.live ⟨45421, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨45422, by decide⟩, .live ⟨45423, by decide⟩),
  (.live ⟨45424, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨45425, by decide⟩, .live ⟨45426, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨45427, by decide⟩),
  (.live ⟨45428, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨45429, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨45430, by decide⟩),
  (.live ⟨45431, by decide⟩, .live ⟨45432, by decide⟩),
  (.live ⟨45433, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨45434, by decide⟩, .live ⟨45435, by decide⟩),
  (.live ⟨45436, by decide⟩, .live ⟨45437, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨45438, by decide⟩),
  (.live ⟨45439, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨45440, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨45441, by decide⟩, .live ⟨45442, by decide⟩),
  (.live ⟨45443, by decide⟩, .live ⟨45444, by decide⟩),
  (.live ⟨45445, by decide⟩, .live ⟨45446, by decide⟩),
  (.live ⟨45447, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨45448, by decide⟩, .live ⟨45449, by decide⟩),
  (.live ⟨45450, by decide⟩, .live ⟨45451, by decide⟩),
  (.live ⟨45452, by decide⟩, .live ⟨45453, by decide⟩),
  (.live ⟨45454, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨45455, by decide⟩),
  (.live ⟨45456, by decide⟩, .live ⟨45457, by decide⟩),
  (.live ⟨45458, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨45459, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45460, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨45461, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨45462, by decide⟩, .live ⟨45463, by decide⟩),
  (.live ⟨45464, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨45465, by decide⟩),
  (.live ⟨45466, by decide⟩, .live ⟨45467, by decide⟩),
  (.live ⟨45468, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨45469, by decide⟩, .live ⟨45470, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨45471, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨45472, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨45473, by decide⟩, .live ⟨45474, by decide⟩),
  (.live ⟨45475, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨45476, by decide⟩),
  (.live ⟨45477, by decide⟩, .live ⟨45478, by decide⟩),
  (.live ⟨45479, by decide⟩, .live ⟨45480, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨45481, by decide⟩),
  (.live ⟨45482, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 36449) (.missing, .missing)
def part0 : List ℕ := [36449, 36450, 36451, 36452, 36453, 36454, 36455, 36456, 36457, 36458, 36459, 36460, 36461, 36462, 36463, 36464]
def part1 : List ℕ := [36465, 36466, 36467, 36468, 36469, 36470, 36471, 36472, 36473, 36474, 36475, 36476, 36477, 36478, 36479, 36480]
def part2 : List ℕ := [36481, 36482, 36483, 36484, 36485, 36486, 36487, 36488, 36489, 36490, 36491, 36492, 36493, 36494, 36495, 36496]
def part3 : List ℕ := [36497, 36498, 36499, 36500, 36501, 36502, 36503, 36504, 36505, 36506, 36507, 36508, 36509, 36510, 36511, 36512]
def part4 : List ℕ := [36513, 36514, 36515, 36516, 36517, 36518, 36519, 36520, 36521, 36522, 36523, 36524, 36525, 36526, 36527, 36528]
def part5 : List ℕ := [36529, 36530, 36531, 36532, 36533, 36534, 36535, 36536, 36537, 36538, 36539, 36540, 36541, 36542, 36543, 36544]
def part6 : List ℕ := [36545, 36546, 36547, 36548, 36549, 36550, 36551, 36552, 36553, 36554, 36555, 36556, 36557, 36558, 36559, 36560]
def part7 : List ℕ := [36561, 36562, 36563, 36564, 36565, 36566, 36567, 36568, 36569, 36570, 36571, 36572, 36573, 36574, 36575, 36576]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 36449 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 36449 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 36449 36577 := isem_of_all desc 46291 36449 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_36449
