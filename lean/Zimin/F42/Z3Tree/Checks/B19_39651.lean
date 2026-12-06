import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_39651`: parents 39651 … 39778

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 39651 39779` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_39651
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨48433, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨48434, by decide⟩),
  (.live ⟨48435, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨48436, by decide⟩),
  (.live ⟨48437, by decide⟩, .live ⟨48438, by decide⟩),
  (.live ⟨48439, by decide⟩, .live ⟨48440, by decide⟩),
  (.live ⟨48441, by decide⟩, .live ⟨48442, by decide⟩),
  (.live ⟨48443, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨48444, by decide⟩),
  (.live ⟨48445, by decide⟩, .live ⟨48446, by decide⟩),
  (.live ⟨48447, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨48448, by decide⟩, .live ⟨48449, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨48450, by decide⟩),
  (.live ⟨48451, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,false,true,true,true]),
  (.live ⟨48452, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨48453, by decide⟩),
  (.live ⟨48454, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true]),
  (.live ⟨48455, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨48456, by decide⟩, .live ⟨48457, by decide⟩),
  (.live ⟨48458, by decide⟩, .live ⟨48459, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨48460, by decide⟩),
  (.live ⟨48461, by decide⟩, .live ⟨48462, by decide⟩),
  (.live ⟨48463, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨48464, by decide⟩),
  (.live ⟨48465, by decide⟩, .live ⟨48466, by decide⟩),
  (.live ⟨48467, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨48468, by decide⟩, .live ⟨48469, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨48470, by decide⟩),
  (.live ⟨48471, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨48472, by decide⟩, .live ⟨48473, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨48474, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨48475, by decide⟩),
  (.live ⟨48476, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨48477, by decide⟩),
  (.live ⟨48478, by decide⟩, .live ⟨48479, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨48480, by decide⟩),
  (.live ⟨48481, by decide⟩, .live ⟨48482, by decide⟩),
  (.live ⟨48483, by decide⟩, .live ⟨48484, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨48485, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨48486, by decide⟩),
  (.live ⟨48487, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,true,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨48488, by decide⟩),
  (.live ⟨48489, by decide⟩, .live ⟨48490, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,false], .live ⟨48491, by decide⟩),
  (.live ⟨48492, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,false,true,true,true]),
  (.live ⟨48493, by decide⟩, .live ⟨48494, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨48495, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨48496, by decide⟩),
  (.live ⟨48497, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨48498, by decide⟩, .live ⟨48499, by decide⟩),
  (.live ⟨48500, by decide⟩, .live ⟨48501, by decide⟩),
  (.live ⟨48502, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨48503, by decide⟩, .live ⟨48504, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨48505, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨48506, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨48507, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨48508, by decide⟩),
  (.live ⟨48509, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨48510, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨48511, by decide⟩, .live ⟨48512, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨48513, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨48514, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨48515, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨48516, by decide⟩, .live ⟨48517, by decide⟩),
  (.live ⟨48518, by decide⟩, .live ⟨48519, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨48520, by decide⟩, .live ⟨48521, by decide⟩),
  (.live ⟨48522, by decide⟩, .live ⟨48523, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨48524, by decide⟩),
  (.live ⟨48525, by decide⟩, .live ⟨48526, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨48527, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨48528, by decide⟩, .live ⟨48529, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨48530, by decide⟩, .live ⟨48531, by decide⟩),
  (.live ⟨48532, by decide⟩, .live ⟨48533, by decide⟩),
  (.live ⟨48534, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨48535, by decide⟩, .live ⟨48536, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨48537, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨48538, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨48539, by decide⟩, .live ⟨48540, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨48541, by decide⟩),
  (.live ⟨48542, by decide⟩, .live ⟨48543, by decide⟩),
  (.live ⟨48544, by decide⟩, .live ⟨48545, by decide⟩),
  (.live ⟨48546, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨48547, by decide⟩, .live ⟨48548, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨48549, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨48550, by decide⟩),
  (.live ⟨48551, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨48552, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨48553, by decide⟩),
  (.live ⟨48554, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨48555, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨48556, by decide⟩, .live ⟨48557, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨48558, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨48559, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨48560, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨48561, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨48562, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨48563, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨48564, by decide⟩),
  (.live ⟨48565, by decide⟩, .live ⟨48566, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨48567, by decide⟩),
  (.live ⟨48568, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨48569, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨48570, by decide⟩, .live ⟨48571, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨48572, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 39651) (.missing, .missing)
def part0 : List ℕ := [39651, 39652, 39653, 39654, 39655, 39656, 39657, 39658, 39659, 39660, 39661, 39662, 39663, 39664, 39665, 39666]
def part1 : List ℕ := [39667, 39668, 39669, 39670, 39671, 39672, 39673, 39674, 39675, 39676, 39677, 39678, 39679, 39680, 39681, 39682]
def part2 : List ℕ := [39683, 39684, 39685, 39686, 39687, 39688, 39689, 39690, 39691, 39692, 39693, 39694, 39695, 39696, 39697, 39698]
def part3 : List ℕ := [39699, 39700, 39701, 39702, 39703, 39704, 39705, 39706, 39707, 39708, 39709, 39710, 39711, 39712, 39713, 39714]
def part4 : List ℕ := [39715, 39716, 39717, 39718, 39719, 39720, 39721, 39722, 39723, 39724, 39725, 39726, 39727, 39728, 39729, 39730]
def part5 : List ℕ := [39731, 39732, 39733, 39734, 39735, 39736, 39737, 39738, 39739, 39740, 39741, 39742, 39743, 39744, 39745, 39746]
def part6 : List ℕ := [39747, 39748, 39749, 39750, 39751, 39752, 39753, 39754, 39755, 39756, 39757, 39758, 39759, 39760, 39761, 39762]
def part7 : List ℕ := [39763, 39764, 39765, 39766, 39767, 39768, 39769, 39770, 39771, 39772, 39773, 39774, 39775, 39776, 39777, 39778]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 39651 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 39651 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 39651 39779 := isem_of_all desc 54811 39651 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_39651
