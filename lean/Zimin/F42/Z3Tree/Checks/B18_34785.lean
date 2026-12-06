import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_34785`: parents 34785 … 34912

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 34785 34913` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_34785
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨43506, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨43507, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨43508, by decide⟩, .live ⟨43509, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨43510, by decide⟩),
  (.live ⟨43511, by decide⟩, .live ⟨43512, by decide⟩),
  (.live ⟨43513, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨43514, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨43515, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨43516, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨43517, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨43518, by decide⟩, .live ⟨43519, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨43520, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨43521, by decide⟩, .live ⟨43522, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨43523, by decide⟩),
  (.live ⟨43524, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,true,false], .live ⟨43525, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨43526, by decide⟩),
  (.live ⟨43527, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨43528, by decide⟩, .live ⟨43529, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨43530, by decide⟩),
  (.live ⟨43531, by decide⟩, .live ⟨43532, by decide⟩),
  (.live ⟨43533, by decide⟩, .live ⟨43534, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨43535, by decide⟩),
  (.live ⟨43536, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨43537, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨43538, by decide⟩),
  (.live ⟨43539, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨43540, by decide⟩, .live ⟨43541, by decide⟩),
  (.live ⟨43542, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨43543, by decide⟩, .live ⟨43544, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨43545, by decide⟩),
  (.live ⟨43546, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨43547, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨43548, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨43549, by decide⟩, .live ⟨43550, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨43551, by decide⟩),
  (.live ⟨43552, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨43553, by decide⟩, .live ⟨43554, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨43555, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨43556, by decide⟩),
  (.live ⟨43557, by decide⟩, .live ⟨43558, by decide⟩),
  (.live ⟨43559, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨43560, by decide⟩, .live ⟨43561, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨43562, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨43563, by decide⟩, .live ⟨43564, by decide⟩),
  (.live ⟨43565, by decide⟩, .live ⟨43566, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨43567, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .live ⟨43568, by decide⟩),
  (.live ⟨43569, by decide⟩, .live ⟨43570, by decide⟩),
  (.live ⟨43571, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨43572, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨43573, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨43574, by decide⟩),
  (.live ⟨43575, by decide⟩, .live ⟨43576, by decide⟩),
  (.live ⟨43577, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨43578, by decide⟩, .live ⟨43579, by decide⟩),
  (.live ⟨43580, by decide⟩, .live ⟨43581, by decide⟩),
  (.live ⟨43582, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨43583, by decide⟩, .live ⟨43584, by decide⟩),
  (.live ⟨43585, by decide⟩, .live ⟨43586, by decide⟩),
  (.live ⟨43587, by decide⟩, .live ⟨43588, by decide⟩),
  (.live ⟨43589, by decide⟩, .live ⟨43590, by decide⟩),
  (.live ⟨43591, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨43592, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨43593, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨43594, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨43595, by decide⟩, .live ⟨43596, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨43597, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨43598, by decide⟩),
  (.live ⟨43599, by decide⟩, .live ⟨43600, by decide⟩),
  (.live ⟨43601, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨43602, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨43603, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨43604, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨43605, by decide⟩, .live ⟨43606, by decide⟩),
  (.live ⟨43607, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨43608, by decide⟩),
  (.live ⟨43609, by decide⟩, .live ⟨43610, by decide⟩),
  (.live ⟨43611, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.live ⟨43612, by decide⟩, .live ⟨43613, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨43614, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨43615, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨43616, by decide⟩, .live ⟨43617, by decide⟩),
  (.live ⟨43618, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨43619, by decide⟩),
  (.live ⟨43620, by decide⟩, .live ⟨43621, by decide⟩),
  (.live ⟨43622, by decide⟩, .live ⟨43623, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨43624, by decide⟩),
  (.live ⟨43625, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨43626, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨43627, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨43628, by decide⟩),
  (.live ⟨43629, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨43630, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨43631, by decide⟩),
  (.live ⟨43632, by decide⟩, .live ⟨43633, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨43634, by decide⟩),
  (.live ⟨43635, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨43636, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨43637, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨43638, by decide⟩, .live ⟨43639, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨43640, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨43641, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true,true,false,false,true,true,false,false]⟩ [true,false,true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 34785) (.missing, .missing)
def part0 : List ℕ := [34785, 34786, 34787, 34788, 34789, 34790, 34791, 34792, 34793, 34794, 34795, 34796, 34797, 34798, 34799, 34800]
def part1 : List ℕ := [34801, 34802, 34803, 34804, 34805, 34806, 34807, 34808, 34809, 34810, 34811, 34812, 34813, 34814, 34815, 34816]
def part2 : List ℕ := [34817, 34818, 34819, 34820, 34821, 34822, 34823, 34824, 34825, 34826, 34827, 34828, 34829, 34830, 34831, 34832]
def part3 : List ℕ := [34833, 34834, 34835, 34836, 34837, 34838, 34839, 34840, 34841, 34842, 34843, 34844, 34845, 34846, 34847, 34848]
def part4 : List ℕ := [34849, 34850, 34851, 34852, 34853, 34854, 34855, 34856, 34857, 34858, 34859, 34860, 34861, 34862, 34863, 34864]
def part5 : List ℕ := [34865, 34866, 34867, 34868, 34869, 34870, 34871, 34872, 34873, 34874, 34875, 34876, 34877, 34878, 34879, 34880]
def part6 : List ℕ := [34881, 34882, 34883, 34884, 34885, 34886, 34887, 34888, 34889, 34890, 34891, 34892, 34893, 34894, 34895, 34896]
def part7 : List ℕ := [34897, 34898, 34899, 34900, 34901, 34902, 34903, 34904, 34905, 34906, 34907, 34908, 34909, 34910, 34911, 34912]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 34785 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 34785 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 34785 34913 := isem_of_all desc 46291 34785 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_34785
