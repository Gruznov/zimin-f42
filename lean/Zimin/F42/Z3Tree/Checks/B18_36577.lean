import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_36577`: parents 36577 … 36704

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 36577 36705` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_36577
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45483, by decide⟩),
  (.live ⟨45484, by decide⟩, .live ⟨45485, by decide⟩),
  (.live ⟨45486, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨45487, by decide⟩),
  (.live ⟨45488, by decide⟩, .live ⟨45489, by decide⟩),
  (.live ⟨45490, by decide⟩, .live ⟨45491, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨45492, by decide⟩),
  (.live ⟨45493, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨45494, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨45495, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨45496, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨45497, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨45498, by decide⟩),
  (.live ⟨45499, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨45500, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨45501, by decide⟩),
  (.live ⟨45502, by decide⟩, .live ⟨45503, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨45504, by decide⟩),
  (.live ⟨45505, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨45506, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨45507, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨45508, by decide⟩, .live ⟨45509, by decide⟩),
  (.live ⟨45510, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45511, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨45512, by decide⟩),
  (.live ⟨45513, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨45514, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨45515, by decide⟩, .live ⟨45516, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨45517, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨45518, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨45519, by decide⟩, .live ⟨45520, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨45521, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨45522, by decide⟩, .live ⟨45523, by decide⟩),
  (.live ⟨45524, by decide⟩, .live ⟨45525, by decide⟩),
  (.live ⟨45526, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨45527, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨45528, by decide⟩, .live ⟨45529, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨45530, by decide⟩),
  (.live ⟨45531, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨45532, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨45533, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨45534, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨45535, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨45536, by decide⟩),
  (.live ⟨45537, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨45538, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨45539, by decide⟩),
  (.live ⟨45540, by decide⟩, .live ⟨45541, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨45542, by decide⟩),
  (.live ⟨45543, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨45544, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨45545, by decide⟩, .live ⟨45546, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨45547, by decide⟩),
  (.live ⟨45548, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨45549, by decide⟩, .live ⟨45550, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨45551, by decide⟩),
  (.live ⟨45552, by decide⟩, .live ⟨45553, by decide⟩),
  (.live ⟨45554, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨45555, by decide⟩, .live ⟨45556, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨45557, by decide⟩),
  (.live ⟨45558, by decide⟩, .live ⟨45559, by decide⟩),
  (.live ⟨45560, by decide⟩, .live ⟨45561, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨45562, by decide⟩),
  (.live ⟨45563, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨45564, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨45565, by decide⟩, .live ⟨45566, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨45567, by decide⟩),
  (.live ⟨45568, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨45569, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨45570, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨45571, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨45572, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨45573, by decide⟩),
  (.live ⟨45574, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨45575, by decide⟩),
  (.live ⟨45576, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨45577, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨45578, by decide⟩, .live ⟨45579, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨45580, by decide⟩),
  (.live ⟨45581, by decide⟩, .live ⟨45582, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45583, by decide⟩),
  (.live ⟨45584, by decide⟩, .live ⟨45585, by decide⟩),
  (.live ⟨45586, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨45587, by decide⟩, .live ⟨45588, by decide⟩),
  (.live ⟨45589, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨45590, by decide⟩),
  (.live ⟨45591, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.live ⟨45592, by decide⟩, .live ⟨45593, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨45594, by decide⟩),
  (.live ⟨45595, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨45596, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨45597, by decide⟩, .live ⟨45598, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨45599, by decide⟩),
  (.live ⟨45600, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨45601, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨45602, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨45603, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨45604, by decide⟩),
  (.live ⟨45605, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨45606, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨45607, by decide⟩, .live ⟨45608, by decide⟩),
  (.live ⟨45609, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨45610, by decide⟩, .live ⟨45611, by decide⟩),
  (.live ⟨45612, by decide⟩, .live ⟨45613, by decide⟩),
  (.live ⟨45614, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨45615, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨45616, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨45617, by decide⟩, .live ⟨45618, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨45619, by decide⟩),
  (.live ⟨45620, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨45621, by decide⟩, .live ⟨45622, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨45623, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 36577) (.missing, .missing)
def part0 : List ℕ := [36577, 36578, 36579, 36580, 36581, 36582, 36583, 36584, 36585, 36586, 36587, 36588, 36589, 36590, 36591, 36592]
def part1 : List ℕ := [36593, 36594, 36595, 36596, 36597, 36598, 36599, 36600, 36601, 36602, 36603, 36604, 36605, 36606, 36607, 36608]
def part2 : List ℕ := [36609, 36610, 36611, 36612, 36613, 36614, 36615, 36616, 36617, 36618, 36619, 36620, 36621, 36622, 36623, 36624]
def part3 : List ℕ := [36625, 36626, 36627, 36628, 36629, 36630, 36631, 36632, 36633, 36634, 36635, 36636, 36637, 36638, 36639, 36640]
def part4 : List ℕ := [36641, 36642, 36643, 36644, 36645, 36646, 36647, 36648, 36649, 36650, 36651, 36652, 36653, 36654, 36655, 36656]
def part5 : List ℕ := [36657, 36658, 36659, 36660, 36661, 36662, 36663, 36664, 36665, 36666, 36667, 36668, 36669, 36670, 36671, 36672]
def part6 : List ℕ := [36673, 36674, 36675, 36676, 36677, 36678, 36679, 36680, 36681, 36682, 36683, 36684, 36685, 36686, 36687, 36688]
def part7 : List ℕ := [36689, 36690, 36691, 36692, 36693, 36694, 36695, 36696, 36697, 36698, 36699, 36700, 36701, 36702, 36703, 36704]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 36577 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 36577 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 36577 36705 := isem_of_all desc 46291 36577 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_36577
