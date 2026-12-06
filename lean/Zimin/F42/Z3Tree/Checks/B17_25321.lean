import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_25321`: parents 25321 … 25448

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 25321 25449` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_25321
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,false,false,false], .live ⟨33393, by decide⟩),
  (.live ⟨33394, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨33395, by decide⟩, .live ⟨33396, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,true,false,false,false], .live ⟨33397, by decide⟩),
  (.live ⟨33398, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨33399, by decide⟩, .live ⟨33400, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .live ⟨33401, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨33402, by decide⟩),
  (.live ⟨33403, by decide⟩, .live ⟨33404, by decide⟩),
  (.live ⟨33405, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨33406, by decide⟩),
  (.live ⟨33407, by decide⟩, .live ⟨33408, by decide⟩),
  (.live ⟨33409, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨33410, by decide⟩, .live ⟨33411, by decide⟩),
  (.live ⟨33412, by decide⟩, .live ⟨33413, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨33414, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨33415, by decide⟩),
  (.live ⟨33416, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨33417, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨33418, by decide⟩),
  (.live ⟨33419, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨33420, by decide⟩, .live ⟨33421, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨33422, by decide⟩),
  (.live ⟨33423, by decide⟩, .live ⟨33424, by decide⟩),
  (.live ⟨33425, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨33426, by decide⟩),
  (.live ⟨33427, by decide⟩, .live ⟨33428, by decide⟩),
  (.live ⟨33429, by decide⟩, .live ⟨33430, by decide⟩),
  (.live ⟨33431, by decide⟩, .live ⟨33432, by decide⟩),
  (.live ⟨33433, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨33434, by decide⟩),
  (.live ⟨33435, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨33436, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,true,false,false,false], .live ⟨33437, by decide⟩),
  (.live ⟨33438, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨33439, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,false,false,false], .live ⟨33440, by decide⟩),
  (.live ⟨33441, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨33442, by decide⟩, .live ⟨33443, by decide⟩),
  (.live ⟨33444, by decide⟩, .live ⟨33445, by decide⟩),
  (.live ⟨33446, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨33447, by decide⟩),
  (.live ⟨33448, by decide⟩, .live ⟨33449, by decide⟩),
  (.live ⟨33450, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨33451, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .live ⟨33452, by decide⟩),
  (.live ⟨33453, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨33454, by decide⟩, .live ⟨33455, by decide⟩),
  (.live ⟨33456, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨33457, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨33458, by decide⟩),
  (.live ⟨33459, by decide⟩, .live ⟨33460, by decide⟩),
  (.live ⟨33461, by decide⟩, .live ⟨33462, by decide⟩),
  (.live ⟨33463, by decide⟩, .live ⟨33464, by decide⟩),
  (.live ⟨33465, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨33466, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .live ⟨33467, by decide⟩),
  (.live ⟨33468, by decide⟩, .live ⟨33469, by decide⟩),
  (.live ⟨33470, by decide⟩, .live ⟨33471, by decide⟩),
  (.live ⟨33472, by decide⟩, .live ⟨33473, by decide⟩),
  (.live ⟨33474, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨33475, by decide⟩),
  (.live ⟨33476, by decide⟩, .live ⟨33477, by decide⟩),
  (.live ⟨33478, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨33479, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨33480, by decide⟩, .live ⟨33481, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨33482, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨33483, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨33484, by decide⟩),
  (.live ⟨33485, by decide⟩, .live ⟨33486, by decide⟩),
  (.live ⟨33487, by decide⟩, .live ⟨33488, by decide⟩),
  (.live ⟨33489, by decide⟩, .live ⟨33490, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨33491, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨33492, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨33493, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨33494, by decide⟩),
  (.live ⟨33495, by decide⟩, .live ⟨33496, by decide⟩),
  (.live ⟨33497, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨33498, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨33499, by decide⟩, .live ⟨33500, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨33501, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨33502, by decide⟩),
  (.live ⟨33503, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨33504, by decide⟩, .live ⟨33505, by decide⟩),
  (.live ⟨33506, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨33507, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨33508, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false], .live ⟨33509, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨33510, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨33511, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨33512, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨33513, by decide⟩, .live ⟨33514, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨33515, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨33516, by decide⟩),
  (.live ⟨33517, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨33518, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨33519, by decide⟩),
  (.live ⟨33520, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨33521, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨33522, by decide⟩, .live ⟨33523, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨33524, by decide⟩),
  (.live ⟨33525, by decide⟩, .live ⟨33526, by decide⟩),
  (.live ⟨33527, by decide⟩, .live ⟨33528, by decide⟩),
  (.live ⟨33529, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨33530, by decide⟩, .live ⟨33531, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨33532, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨33533, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨33534, by decide⟩, .live ⟨33535, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨33536, by decide⟩),
  (.live ⟨33537, by decide⟩, .live ⟨33538, by decide⟩),
  (.live ⟨33539, by decide⟩, .live ⟨33540, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 25321) (.missing, .missing)
def part0 : List ℕ := [25321, 25322, 25323, 25324, 25325, 25326, 25327, 25328, 25329, 25330, 25331, 25332, 25333, 25334, 25335, 25336]
def part1 : List ℕ := [25337, 25338, 25339, 25340, 25341, 25342, 25343, 25344, 25345, 25346, 25347, 25348, 25349, 25350, 25351, 25352]
def part2 : List ℕ := [25353, 25354, 25355, 25356, 25357, 25358, 25359, 25360, 25361, 25362, 25363, 25364, 25365, 25366, 25367, 25368]
def part3 : List ℕ := [25369, 25370, 25371, 25372, 25373, 25374, 25375, 25376, 25377, 25378, 25379, 25380, 25381, 25382, 25383, 25384]
def part4 : List ℕ := [25385, 25386, 25387, 25388, 25389, 25390, 25391, 25392, 25393, 25394, 25395, 25396, 25397, 25398, 25399, 25400]
def part5 : List ℕ := [25401, 25402, 25403, 25404, 25405, 25406, 25407, 25408, 25409, 25410, 25411, 25412, 25413, 25414, 25415, 25416]
def part6 : List ℕ := [25417, 25418, 25419, 25420, 25421, 25422, 25423, 25424, 25425, 25426, 25427, 25428, 25429, 25430, 25431, 25432]
def part7 : List ℕ := [25433, 25434, 25435, 25436, 25437, 25438, 25439, 25440, 25441, 25442, 25443, 25444, 25445, 25446, 25447, 25448]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 25321 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 25321 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 25321 25449 := isem_of_all desc 37411 25321 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_25321
