import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_42851`: parents 42851 … 42978

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 42851 42979` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_42851
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨51487, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨51488, by decide⟩, .live ⟨51489, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,false,true,true]⟩ [true,false,false,true,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨51490, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨51491, by decide⟩, .live ⟨51492, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true,true,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51493, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨51494, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨51495, by decide⟩, .live ⟨51496, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨51497, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨51498, by decide⟩, .live ⟨51499, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨51500, by decide⟩),
  (.live ⟨51501, by decide⟩, .live ⟨51502, by decide⟩),
  (.live ⟨51503, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨51504, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51505, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨51506, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨51507, by decide⟩, .live ⟨51508, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨51509, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨51510, by decide⟩, .live ⟨51511, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨51512, by decide⟩),
  (.live ⟨51513, by decide⟩, .live ⟨51514, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,true,false], .live ⟨51515, by decide⟩),
  (.live ⟨51516, by decide⟩, .live ⟨51517, by decide⟩),
  (.live ⟨51518, by decide⟩, .live ⟨51519, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨51520, by decide⟩),
  (.live ⟨51521, by decide⟩, .live ⟨51522, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨51523, by decide⟩, .live ⟨51524, by decide⟩),
  (.live ⟨51525, by decide⟩, .live ⟨51526, by decide⟩),
  (.live ⟨51527, by decide⟩, .live ⟨51528, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,false,true,true,false], .live ⟨51529, by decide⟩),
  (.live ⟨51530, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨51531, by decide⟩, .live ⟨51532, by decide⟩),
  (.live ⟨51533, by decide⟩, .live ⟨51534, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨51535, by decide⟩, .live ⟨51536, by decide⟩),
  (.live ⟨51537, by decide⟩, .live ⟨51538, by decide⟩),
  (.live ⟨51539, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨51540, by decide⟩, .live ⟨51541, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨51542, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨51543, by decide⟩, .live ⟨51544, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨51545, by decide⟩, .live ⟨51546, by decide⟩),
  (.live ⟨51547, by decide⟩, .live ⟨51548, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨51549, by decide⟩, .live ⟨51550, by decide⟩),
  (.live ⟨51551, by decide⟩, .live ⟨51552, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨51553, by decide⟩),
  (.live ⟨51554, by decide⟩, .live ⟨51555, by decide⟩),
  (.live ⟨51556, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨51557, by decide⟩, .live ⟨51558, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨51559, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨51560, by decide⟩, .live ⟨51561, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51562, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨51563, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,true,true,false], .live ⟨51564, by decide⟩),
  (.live ⟨51565, by decide⟩, .live ⟨51566, by decide⟩),
  (.live ⟨51567, by decide⟩, .live ⟨51568, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨51569, by decide⟩),
  (.live ⟨51570, by decide⟩, .live ⟨51571, by decide⟩),
  (.live ⟨51572, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨51573, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51574, by decide⟩),
  (.live ⟨51575, by decide⟩, .live ⟨51576, by decide⟩),
  (.live ⟨51577, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨51578, by decide⟩, .live ⟨51579, by decide⟩),
  (.live ⟨51580, by decide⟩, .live ⟨51581, by decide⟩),
  (.live ⟨51582, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨51583, by decide⟩, .live ⟨51584, by decide⟩),
  (.live ⟨51585, by decide⟩, .live ⟨51586, by decide⟩),
  (.live ⟨51587, by decide⟩, .live ⟨51588, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨51589, by decide⟩, .live ⟨51590, by decide⟩),
  (.live ⟨51591, by decide⟩, .live ⟨51592, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨51593, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,true,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨51594, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨51595, by decide⟩, .live ⟨51596, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨51597, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨51598, by decide⟩, .live ⟨51599, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨51600, by decide⟩, .live ⟨51601, by decide⟩),
  (.live ⟨51602, by decide⟩, .live ⟨51603, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨51604, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51605, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨51606, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨51607, by decide⟩, .live ⟨51608, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨51609, by decide⟩),
  (.live ⟨51610, by decide⟩, .live ⟨51611, by decide⟩),
  (.live ⟨51612, by decide⟩, .live ⟨51613, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨51614, by decide⟩, .live ⟨51615, by decide⟩),
  (.live ⟨51616, by decide⟩, .live ⟨51617, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨51618, by decide⟩, .live ⟨51619, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨51620, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨51621, by decide⟩, .live ⟨51622, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨51623, by decide⟩),
  (.live ⟨51624, by decide⟩, .live ⟨51625, by decide⟩),
  (.live ⟨51626, by decide⟩, .live ⟨51627, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨51628, by decide⟩, .live ⟨51629, by decide⟩),
  (.live ⟨51630, by decide⟩, .live ⟨51631, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨51632, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 42851) (.missing, .missing)
def part0 : List ℕ := [42851, 42852, 42853, 42854, 42855, 42856, 42857, 42858, 42859, 42860, 42861, 42862, 42863, 42864, 42865, 42866]
def part1 : List ℕ := [42867, 42868, 42869, 42870, 42871, 42872, 42873, 42874, 42875, 42876, 42877, 42878, 42879, 42880, 42881, 42882]
def part2 : List ℕ := [42883, 42884, 42885, 42886, 42887, 42888, 42889, 42890, 42891, 42892, 42893, 42894, 42895, 42896, 42897, 42898]
def part3 : List ℕ := [42899, 42900, 42901, 42902, 42903, 42904, 42905, 42906, 42907, 42908, 42909, 42910, 42911, 42912, 42913, 42914]
def part4 : List ℕ := [42915, 42916, 42917, 42918, 42919, 42920, 42921, 42922, 42923, 42924, 42925, 42926, 42927, 42928, 42929, 42930]
def part5 : List ℕ := [42931, 42932, 42933, 42934, 42935, 42936, 42937, 42938, 42939, 42940, 42941, 42942, 42943, 42944, 42945, 42946]
def part6 : List ℕ := [42947, 42948, 42949, 42950, 42951, 42952, 42953, 42954, 42955, 42956, 42957, 42958, 42959, 42960, 42961, 42962]
def part7 : List ℕ := [42963, 42964, 42965, 42966, 42967, 42968, 42969, 42970, 42971, 42972, 42973, 42974, 42975, 42976, 42977, 42978]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 42851 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 42851 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 42851 42979 := isem_of_all desc 54811 42851 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_42851
