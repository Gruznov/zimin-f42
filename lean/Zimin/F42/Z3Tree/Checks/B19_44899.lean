import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_44899`: parents 44899 … 45026

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 44899 45027` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_44899
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53521, by decide⟩),
  (.live ⟨53522, by decide⟩, .live ⟨53523, by decide⟩),
  (.live ⟨53524, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨53525, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨53526, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,false,true,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true,false,false,true]),
  (.live ⟨53527, by decide⟩, .live ⟨53528, by decide⟩),
  (.live ⟨53529, by decide⟩, .live ⟨53530, by decide⟩),
  (.live ⟨53531, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨53532, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨53533, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨53534, by decide⟩, .live ⟨53535, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,false,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨53536, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true,true,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨53537, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,false,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨53538, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨53539, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,false,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,true,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨53540, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨53541, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53542, by decide⟩),
  (.live ⟨53543, by decide⟩, .live ⟨53544, by decide⟩),
  (.live ⟨53545, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,true,true,false,true,true,false,false,false]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨53546, by decide⟩),
  (.live ⟨53547, by decide⟩, .live ⟨53548, by decide⟩),
  (.live ⟨53549, by decide⟩, .live ⟨53550, by decide⟩),
  (.live ⟨53551, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨53552, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨53553, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,false,true,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true]),
  (.live ⟨53554, by decide⟩, .live ⟨53555, by decide⟩),
  (.live ⟨53556, by decide⟩, .live ⟨53557, by decide⟩),
  (.live ⟨53558, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨53559, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨53560, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨53561, by decide⟩, .live ⟨53562, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,false,true,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨53563, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨53564, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨53565, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨53566, by decide⟩),
  (.live ⟨53567, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨53568, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,false,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,true,false,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53569, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨53570, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨53571, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53572, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨53573, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨53574, by decide⟩, .live ⟨53575, by decide⟩),
  (.live ⟨53576, by decide⟩, .live ⟨53577, by decide⟩),
  (.live ⟨53578, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨53579, by decide⟩, .live ⟨53580, by decide⟩),
  (.live ⟨53581, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨53582, by decide⟩, .live ⟨53583, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨53584, by decide⟩),
  (.live ⟨53585, by decide⟩, .live ⟨53586, by decide⟩),
  (.live ⟨53587, by decide⟩, .live ⟨53588, by decide⟩),
  (.live ⟨53589, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨53590, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨53591, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,false,true,true,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,false,true,true,false,true,false,false,true]),
  (.live ⟨53592, by decide⟩, .live ⟨53593, by decide⟩),
  (.live ⟨53594, by decide⟩, .live ⟨53595, by decide⟩),
  (.live ⟨53596, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨53597, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨53598, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨53599, by decide⟩, .live ⟨53600, by decide⟩),
  (.live ⟨53601, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨53602, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,false,true,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53603, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨53604, by decide⟩),
  (.live ⟨53605, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨53606, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨53607, by decide⟩, .live ⟨53608, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,true,false], .live ⟨53609, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨53610, by decide⟩, .live ⟨53611, by decide⟩),
  (.live ⟨53612, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨53613, by decide⟩, .live ⟨53614, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨53615, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨53616, by decide⟩, .live ⟨53617, by decide⟩),
  (.live ⟨53618, by decide⟩, .live ⟨53619, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨53620, by decide⟩, .live ⟨53621, by decide⟩),
  (.live ⟨53622, by decide⟩, .live ⟨53623, by decide⟩),
  (.live ⟨53624, by decide⟩, .live ⟨53625, by decide⟩),
  (.live ⟨53626, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,false,false,true]),
  (.live ⟨53627, by decide⟩, .live ⟨53628, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,true,false,false,false,false,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨53629, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 44899) (.missing, .missing)
def part0 : List ℕ := [44899, 44900, 44901, 44902, 44903, 44904, 44905, 44906, 44907, 44908, 44909, 44910, 44911, 44912, 44913, 44914]
def part1 : List ℕ := [44915, 44916, 44917, 44918, 44919, 44920, 44921, 44922, 44923, 44924, 44925, 44926, 44927, 44928, 44929, 44930]
def part2 : List ℕ := [44931, 44932, 44933, 44934, 44935, 44936, 44937, 44938, 44939, 44940, 44941, 44942, 44943, 44944, 44945, 44946]
def part3 : List ℕ := [44947, 44948, 44949, 44950, 44951, 44952, 44953, 44954, 44955, 44956, 44957, 44958, 44959, 44960, 44961, 44962]
def part4 : List ℕ := [44963, 44964, 44965, 44966, 44967, 44968, 44969, 44970, 44971, 44972, 44973, 44974, 44975, 44976, 44977, 44978]
def part5 : List ℕ := [44979, 44980, 44981, 44982, 44983, 44984, 44985, 44986, 44987, 44988, 44989, 44990, 44991, 44992, 44993, 44994]
def part6 : List ℕ := [44995, 44996, 44997, 44998, 44999, 45000, 45001, 45002, 45003, 45004, 45005, 45006, 45007, 45008, 45009, 45010]
def part7 : List ℕ := [45011, 45012, 45013, 45014, 45015, 45016, 45017, 45018, 45019, 45020, 45021, 45022, 45023, 45024, 45025, 45026]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 44899 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 44899 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 44899 45027 := isem_of_all desc 54811 44899 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_44899
