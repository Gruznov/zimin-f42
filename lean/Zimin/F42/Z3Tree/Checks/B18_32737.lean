import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_32737`: parents 32737 … 32864

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 32737 32865` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_32737
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨41393, by decide⟩, .live ⟨41394, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨41395, by decide⟩),
  (.live ⟨41396, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨41397, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨41398, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨41399, by decide⟩, .live ⟨41400, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨41401, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨41402, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨41403, by decide⟩, .live ⟨41404, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨41405, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨41406, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨41407, by decide⟩, .live ⟨41408, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨41409, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨41410, by decide⟩, .live ⟨41411, by decide⟩),
  (.live ⟨41412, by decide⟩, .live ⟨41413, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨41414, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true]⟩ [false,true,true,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨41415, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨41416, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨41417, by decide⟩, .live ⟨41418, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨41419, by decide⟩),
  (.live ⟨41420, by decide⟩, .live ⟨41421, by decide⟩),
  (.live ⟨41422, by decide⟩, .live ⟨41423, by decide⟩),
  (.live ⟨41424, by decide⟩, .live ⟨41425, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨41426, by decide⟩, .live ⟨41427, by decide⟩),
  (.live ⟨41428, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨41429, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨41430, by decide⟩, .live ⟨41431, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨41432, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨41433, by decide⟩),
  (.live ⟨41434, by decide⟩, .live ⟨41435, by decide⟩),
  (.live ⟨41436, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨41437, by decide⟩, .live ⟨41438, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨41439, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨41440, by decide⟩),
  (.live ⟨41441, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨41442, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨41443, by decide⟩),
  (.live ⟨41444, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨41445, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨41446, by decide⟩, .live ⟨41447, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨41448, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨41449, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨41450, by decide⟩, .live ⟨41451, by decide⟩),
  (.live ⟨41452, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨41453, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,false], .live ⟨41454, by decide⟩),
  (.live ⟨41455, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨41456, by decide⟩, .live ⟨41457, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨41458, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨41459, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨41460, by decide⟩, .live ⟨41461, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨41462, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨41463, by decide⟩, .live ⟨41464, by decide⟩),
  (.live ⟨41465, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨41466, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨41467, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨41468, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨41469, by decide⟩, .live ⟨41470, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨41471, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨41472, by decide⟩),
  (.live ⟨41473, by decide⟩, .live ⟨41474, by decide⟩),
  (.live ⟨41475, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨41476, by decide⟩, .live ⟨41477, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨41478, by decide⟩, .live ⟨41479, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨41480, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨41481, by decide⟩, .live ⟨41482, by decide⟩),
  (.live ⟨41483, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨41484, by decide⟩),
  (.live ⟨41485, by decide⟩, .live ⟨41486, by decide⟩),
  (.live ⟨41487, by decide⟩, .live ⟨41488, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨41489, by decide⟩),
  (.live ⟨41490, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨41491, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨41492, by decide⟩),
  (.live ⟨41493, by decide⟩, .live ⟨41494, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨41495, by decide⟩),
  (.live ⟨41496, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨41497, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨41498, by decide⟩),
  (.live ⟨41499, by decide⟩, .live ⟨41500, by decide⟩),
  (.live ⟨41501, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨41502, by decide⟩),
  (.live ⟨41503, by decide⟩, .live ⟨41504, by decide⟩),
  (.live ⟨41505, by decide⟩, .live ⟨41506, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨41507, by decide⟩),
  (.live ⟨41508, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨41509, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨41510, by decide⟩),
  (.live ⟨41511, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,false,false,true,true,true]),
  (.live ⟨41512, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨41513, by decide⟩),
  (.live ⟨41514, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨41515, by decide⟩),
  (.live ⟨41516, by decide⟩, .live ⟨41517, by decide⟩),
  (.live ⟨41518, by decide⟩, .live ⟨41519, by decide⟩),
  (.live ⟨41520, by decide⟩, .live ⟨41521, by decide⟩),
  (.live ⟨41522, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨41523, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 32737) (.missing, .missing)
def part0 : List ℕ := [32737, 32738, 32739, 32740, 32741, 32742, 32743, 32744, 32745, 32746, 32747, 32748, 32749, 32750, 32751, 32752]
def part1 : List ℕ := [32753, 32754, 32755, 32756, 32757, 32758, 32759, 32760, 32761, 32762, 32763, 32764, 32765, 32766, 32767, 32768]
def part2 : List ℕ := [32769, 32770, 32771, 32772, 32773, 32774, 32775, 32776, 32777, 32778, 32779, 32780, 32781, 32782, 32783, 32784]
def part3 : List ℕ := [32785, 32786, 32787, 32788, 32789, 32790, 32791, 32792, 32793, 32794, 32795, 32796, 32797, 32798, 32799, 32800]
def part4 : List ℕ := [32801, 32802, 32803, 32804, 32805, 32806, 32807, 32808, 32809, 32810, 32811, 32812, 32813, 32814, 32815, 32816]
def part5 : List ℕ := [32817, 32818, 32819, 32820, 32821, 32822, 32823, 32824, 32825, 32826, 32827, 32828, 32829, 32830, 32831, 32832]
def part6 : List ℕ := [32833, 32834, 32835, 32836, 32837, 32838, 32839, 32840, 32841, 32842, 32843, 32844, 32845, 32846, 32847, 32848]
def part7 : List ℕ := [32849, 32850, 32851, 32852, 32853, 32854, 32855, 32856, 32857, 32858, 32859, 32860, 32861, 32862, 32863, 32864]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 32737 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 32737 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 32737 32865 := isem_of_all desc 46291 32737 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_32737
