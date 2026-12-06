import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_34657`: parents 34657 … 34784

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 34657 34785` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_34657
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨43380, by decide⟩, .live ⟨43381, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨43382, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨43383, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨43384, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨43385, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨43386, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨43387, by decide⟩),
  (.live ⟨43388, by decide⟩, .live ⟨43389, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨43390, by decide⟩),
  (.live ⟨43391, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨43392, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨43393, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨43394, by decide⟩, .live ⟨43395, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨43396, by decide⟩),
  (.live ⟨43397, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨43398, by decide⟩, .live ⟨43399, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨43400, by decide⟩),
  (.live ⟨43401, by decide⟩, .live ⟨43402, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨43403, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨43404, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨43405, by decide⟩, .live ⟨43406, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨43407, by decide⟩),
  (.live ⟨43408, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨43409, by decide⟩, .live ⟨43410, by decide⟩),
  (.live ⟨43411, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨43412, by decide⟩, .live ⟨43413, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨43414, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨43415, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨43416, by decide⟩, .live ⟨43417, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨43418, by decide⟩),
  (.live ⟨43419, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨43420, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨43421, by decide⟩, .live ⟨43422, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨43423, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨43424, by decide⟩, .live ⟨43425, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨43426, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨43427, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨43428, by decide⟩, .live ⟨43429, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨43430, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨43431, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨43432, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨43433, by decide⟩),
  (.live ⟨43434, by decide⟩, .live ⟨43435, by decide⟩),
  (.live ⟨43436, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨43437, by decide⟩, .live ⟨43438, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨43439, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨43440, by decide⟩, .live ⟨43441, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨43442, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨43443, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨43444, by decide⟩, .live ⟨43445, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨43446, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨43447, by decide⟩, .live ⟨43448, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨43449, by decide⟩),
  (.live ⟨43450, by decide⟩, .live ⟨43451, by decide⟩),
  (.live ⟨43452, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨43453, by decide⟩, .live ⟨43454, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨43455, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨43456, by decide⟩, .live ⟨43457, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨43458, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨43459, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨43460, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨43461, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨43462, by decide⟩),
  (.live ⟨43463, by decide⟩, .live ⟨43464, by decide⟩),
  (.live ⟨43465, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨43466, by decide⟩, .live ⟨43467, by decide⟩),
  (.live ⟨43468, by decide⟩, .live ⟨43469, by decide⟩),
  (.live ⟨43470, by decide⟩, .live ⟨43471, by decide⟩),
  (.live ⟨43472, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨43473, by decide⟩, .live ⟨43474, by decide⟩),
  (.live ⟨43475, by decide⟩, .live ⟨43476, by decide⟩),
  (.live ⟨43477, by decide⟩, .live ⟨43478, by decide⟩),
  (.live ⟨43479, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨43480, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨43481, by decide⟩, .live ⟨43482, by decide⟩),
  (.live ⟨43483, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨43484, by decide⟩),
  (.live ⟨43485, by decide⟩, .live ⟨43486, by decide⟩),
  (.live ⟨43487, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨43488, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨43489, by decide⟩),
  (.live ⟨43490, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨43491, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨43492, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨43493, by decide⟩),
  (.live ⟨43494, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨43495, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨43496, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨43497, by decide⟩),
  (.live ⟨43498, by decide⟩, .live ⟨43499, by decide⟩),
  (.live ⟨43500, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨43501, by decide⟩, .live ⟨43502, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨43503, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨43504, by decide⟩, .live ⟨43505, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 34657) (.missing, .missing)
def part0 : List ℕ := [34657, 34658, 34659, 34660, 34661, 34662, 34663, 34664, 34665, 34666, 34667, 34668, 34669, 34670, 34671, 34672]
def part1 : List ℕ := [34673, 34674, 34675, 34676, 34677, 34678, 34679, 34680, 34681, 34682, 34683, 34684, 34685, 34686, 34687, 34688]
def part2 : List ℕ := [34689, 34690, 34691, 34692, 34693, 34694, 34695, 34696, 34697, 34698, 34699, 34700, 34701, 34702, 34703, 34704]
def part3 : List ℕ := [34705, 34706, 34707, 34708, 34709, 34710, 34711, 34712, 34713, 34714, 34715, 34716, 34717, 34718, 34719, 34720]
def part4 : List ℕ := [34721, 34722, 34723, 34724, 34725, 34726, 34727, 34728, 34729, 34730, 34731, 34732, 34733, 34734, 34735, 34736]
def part5 : List ℕ := [34737, 34738, 34739, 34740, 34741, 34742, 34743, 34744, 34745, 34746, 34747, 34748, 34749, 34750, 34751, 34752]
def part6 : List ℕ := [34753, 34754, 34755, 34756, 34757, 34758, 34759, 34760, 34761, 34762, 34763, 34764, 34765, 34766, 34767, 34768]
def part7 : List ℕ := [34769, 34770, 34771, 34772, 34773, 34774, 34775, 34776, 34777, 34778, 34779, 34780, 34781, 34782, 34783, 34784]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 34657 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 34657 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 34657 34785 := isem_of_all desc 46291 34657 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_34657
