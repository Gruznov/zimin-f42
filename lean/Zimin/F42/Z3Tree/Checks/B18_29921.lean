import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_29921`: parents 29921 … 30048

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 29921 30049` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_29921
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,false], .live ⟨38431, by decide⟩),
  (.live ⟨38432, by decide⟩, .live ⟨38433, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,true,false,false,false,true,false], .live ⟨38434, by decide⟩),
  (.live ⟨38435, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨38436, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨38437, by decide⟩, .live ⟨38438, by decide⟩),
  (.live ⟨38439, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨38440, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨38441, by decide⟩),
  (.live ⟨38442, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨38443, by decide⟩),
  (.live ⟨38444, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨38445, by decide⟩, .live ⟨38446, by decide⟩),
  (.live ⟨38447, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨38448, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨38449, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨38450, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨38451, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨38452, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨38453, by decide⟩, .live ⟨38454, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨38455, by decide⟩),
  (.live ⟨38456, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨38457, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨38458, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨38459, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨38460, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨38461, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨38462, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨38463, by decide⟩),
  (.live ⟨38464, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨38465, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨38466, by decide⟩, .live ⟨38467, by decide⟩),
  (.live ⟨38468, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨38469, by decide⟩, .live ⟨38470, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨38471, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨38472, by decide⟩, .live ⟨38473, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨38474, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨38475, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨38476, by decide⟩, .live ⟨38477, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨38478, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨38479, by decide⟩),
  (.live ⟨38480, by decide⟩, .live ⟨38481, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false], .live ⟨38482, by decide⟩),
  (.live ⟨38483, by decide⟩, .live ⟨38484, by decide⟩),
  (.live ⟨38485, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨38486, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨38487, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨38488, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨38489, by decide⟩),
  (.live ⟨38490, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨38491, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨38492, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨38493, by decide⟩),
  (.live ⟨38494, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨38495, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨38496, by decide⟩, .live ⟨38497, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨38498, by decide⟩),
  (.live ⟨38499, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨38500, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨38501, by decide⟩, .live ⟨38502, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨38503, by decide⟩),
  (.live ⟨38504, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨38505, by decide⟩, .live ⟨38506, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,false], .live ⟨38507, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨38508, by decide⟩),
  (.live ⟨38509, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨38510, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,true,true,true,true,false,false,true,false], .live ⟨38511, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨38512, by decide⟩),
  (.live ⟨38513, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨38514, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨38515, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨38516, by decide⟩),
  (.live ⟨38517, by decide⟩, .live ⟨38518, by decide⟩),
  (.live ⟨38519, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨38520, by decide⟩, .live ⟨38521, by decide⟩),
  (.live ⟨38522, by decide⟩, .live ⟨38523, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,false,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨38524, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨38525, by decide⟩, .live ⟨38526, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨38527, by decide⟩),
  (.live ⟨38528, by decide⟩, .live ⟨38529, by decide⟩),
  (.live ⟨38530, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨38531, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨38532, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,true,false,false,true,false], .live ⟨38533, by decide⟩),
  (.live ⟨38534, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨38535, by decide⟩, .live ⟨38536, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨38537, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨38538, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨38539, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨38540, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨38541, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨38542, by decide⟩),
  (.live ⟨38543, by decide⟩, .live ⟨38544, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨38545, by decide⟩),
  (.live ⟨38546, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨38547, by decide⟩),
  (.live ⟨38548, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨38549, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨38550, by decide⟩),
  (.live ⟨38551, by decide⟩, .live ⟨38552, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨38553, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨38554, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨38555, by decide⟩),
  (.live ⟨38556, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨38557, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨38558, by decide⟩, .live ⟨38559, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,false,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨38560, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨38561, by decide⟩),
  (.live ⟨38562, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨38563, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨38564, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨38565, by decide⟩),
  (.live ⟨38566, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨38567, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨38568, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 29921) (.missing, .missing)
def part0 : List ℕ := [29921, 29922, 29923, 29924, 29925, 29926, 29927, 29928, 29929, 29930, 29931, 29932, 29933, 29934, 29935, 29936]
def part1 : List ℕ := [29937, 29938, 29939, 29940, 29941, 29942, 29943, 29944, 29945, 29946, 29947, 29948, 29949, 29950, 29951, 29952]
def part2 : List ℕ := [29953, 29954, 29955, 29956, 29957, 29958, 29959, 29960, 29961, 29962, 29963, 29964, 29965, 29966, 29967, 29968]
def part3 : List ℕ := [29969, 29970, 29971, 29972, 29973, 29974, 29975, 29976, 29977, 29978, 29979, 29980, 29981, 29982, 29983, 29984]
def part4 : List ℕ := [29985, 29986, 29987, 29988, 29989, 29990, 29991, 29992, 29993, 29994, 29995, 29996, 29997, 29998, 29999, 30000]
def part5 : List ℕ := [30001, 30002, 30003, 30004, 30005, 30006, 30007, 30008, 30009, 30010, 30011, 30012, 30013, 30014, 30015, 30016]
def part6 : List ℕ := [30017, 30018, 30019, 30020, 30021, 30022, 30023, 30024, 30025, 30026, 30027, 30028, 30029, 30030, 30031, 30032]
def part7 : List ℕ := [30033, 30034, 30035, 30036, 30037, 30038, 30039, 30040, 30041, 30042, 30043, 30044, 30045, 30046, 30047, 30048]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 29921 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 29921 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 29921 30049 := isem_of_all desc 46291 29921 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_29921
