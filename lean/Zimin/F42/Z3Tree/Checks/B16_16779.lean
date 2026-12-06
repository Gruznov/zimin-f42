import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_16779`: parents 16779 … 16906

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 16779 16907` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_16779
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨23364, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨23365, by decide⟩),
  (.live ⟨23366, by decide⟩, .live ⟨23367, by decide⟩),
  (.live ⟨23368, by decide⟩, .live ⟨23369, by decide⟩),
  (.live ⟨23370, by decide⟩, .live ⟨23371, by decide⟩),
  (.live ⟨23372, by decide⟩, .live ⟨23373, by decide⟩),
  (.live ⟨23374, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨23375, by decide⟩),
  (.live ⟨23376, by decide⟩, .live ⟨23377, by decide⟩),
  (.live ⟨23378, by decide⟩, .live ⟨23379, by decide⟩),
  (.live ⟨23380, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨23381, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨23382, by decide⟩),
  (.live ⟨23383, by decide⟩, .live ⟨23384, by decide⟩),
  (.live ⟨23385, by decide⟩, .live ⟨23386, by decide⟩),
  (.live ⟨23387, by decide⟩, .live ⟨23388, by decide⟩),
  (.live ⟨23389, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨23390, by decide⟩, .live ⟨23391, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨23392, by decide⟩),
  (.live ⟨23393, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨23394, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨23395, by decide⟩),
  (.live ⟨23396, by decide⟩, .live ⟨23397, by decide⟩),
  (.live ⟨23398, by decide⟩, .live ⟨23399, by decide⟩),
  (.live ⟨23400, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨23401, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨23402, by decide⟩),
  (.live ⟨23403, by decide⟩, .live ⟨23404, by decide⟩),
  (.live ⟨23405, by decide⟩, .live ⟨23406, by decide⟩),
  (.live ⟨23407, by decide⟩, .live ⟨23408, by decide⟩),
  (.live ⟨23409, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨23410, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨23411, by decide⟩, .live ⟨23412, by decide⟩),
  (.live ⟨23413, by decide⟩, .live ⟨23414, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨23415, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨23416, by decide⟩),
  (.live ⟨23417, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨23418, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨23419, by decide⟩, .live ⟨23420, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨23421, by decide⟩),
  (.live ⟨23422, by decide⟩, .live ⟨23423, by decide⟩),
  (.live ⟨23424, by decide⟩, .live ⟨23425, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨23426, by decide⟩),
  (.live ⟨23427, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨23428, by decide⟩, .live ⟨23429, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨23430, by decide⟩),
  (.live ⟨23431, by decide⟩, .live ⟨23432, by decide⟩),
  (.live ⟨23433, by decide⟩, .live ⟨23434, by decide⟩),
  (.live ⟨23435, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨23436, by decide⟩, .live ⟨23437, by decide⟩),
  (.live ⟨23438, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨23439, by decide⟩, .live ⟨23440, by decide⟩),
  (.live ⟨23441, by decide⟩, .live ⟨23442, by decide⟩),
  (.live ⟨23443, by decide⟩, .live ⟨23444, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨23445, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,true,false], .live ⟨23446, by decide⟩),
  (.live ⟨23447, by decide⟩, .live ⟨23448, by decide⟩),
  (.live ⟨23449, by decide⟩, .live ⟨23450, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,true,false,false,true,false], .live ⟨23451, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨23452, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨23453, by decide⟩),
  (.live ⟨23454, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨23455, by decide⟩, .live ⟨23456, by decide⟩),
  (.live ⟨23457, by decide⟩, .live ⟨23458, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨23459, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨23460, by decide⟩),
  (.live ⟨23461, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨23462, by decide⟩, .live ⟨23463, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨23464, by decide⟩),
  (.live ⟨23465, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨23466, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨23467, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨23468, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨23469, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨23470, by decide⟩),
  (.live ⟨23471, by decide⟩, .live ⟨23472, by decide⟩),
  (.live ⟨23473, by decide⟩, .live ⟨23474, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨23475, by decide⟩),
  (.live ⟨23476, by decide⟩, .live ⟨23477, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,true,true,true,false,false,true,false], .live ⟨23478, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨23479, by decide⟩),
  (.live ⟨23480, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨23481, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨23482, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,true,false,true,false], .live ⟨23483, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,false,true,false], .live ⟨23484, by decide⟩),
  (.live ⟨23485, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨23486, by decide⟩, .live ⟨23487, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨23488, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨23489, by decide⟩),
  (.live ⟨23490, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨23491, by decide⟩, .live ⟨23492, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨23493, by decide⟩),
  (.live ⟨23494, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨23495, by decide⟩),
  (.live ⟨23496, by decide⟩, .live ⟨23497, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,true,false], .live ⟨23498, by decide⟩),
  (.live ⟨23499, by decide⟩, .live ⟨23500, by decide⟩),
  (.live ⟨23501, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨23502, by decide⟩, .live ⟨23503, by decide⟩),
  (.live ⟨23504, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨23505, by decide⟩, .live ⟨23506, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨23507, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨23508, by decide⟩),
  (.live ⟨23509, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨23510, by decide⟩),
  (.live ⟨23511, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨23512, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨23513, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨23514, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,true,false,true,false], .live ⟨23515, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,true,false,false,true,false], .live ⟨23516, by decide⟩),
  (.live ⟨23517, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨23518, by decide⟩, .live ⟨23519, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .live ⟨23520, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨23521, by decide⟩),
  (.live ⟨23522, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨23523, by decide⟩, .live ⟨23524, by decide⟩),
  (.live ⟨23525, by decide⟩, .live ⟨23526, by decide⟩),
  (.live ⟨23527, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨23528, by decide⟩, .live ⟨23529, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 16779) (.missing, .missing)
def part0 : List ℕ := [16779, 16780, 16781, 16782, 16783, 16784, 16785, 16786, 16787, 16788, 16789, 16790, 16791, 16792, 16793, 16794]
def part1 : List ℕ := [16795, 16796, 16797, 16798, 16799, 16800, 16801, 16802, 16803, 16804, 16805, 16806, 16807, 16808, 16809, 16810]
def part2 : List ℕ := [16811, 16812, 16813, 16814, 16815, 16816, 16817, 16818, 16819, 16820, 16821, 16822, 16823, 16824, 16825, 16826]
def part3 : List ℕ := [16827, 16828, 16829, 16830, 16831, 16832, 16833, 16834, 16835, 16836, 16837, 16838, 16839, 16840, 16841, 16842]
def part4 : List ℕ := [16843, 16844, 16845, 16846, 16847, 16848, 16849, 16850, 16851, 16852, 16853, 16854, 16855, 16856, 16857, 16858]
def part5 : List ℕ := [16859, 16860, 16861, 16862, 16863, 16864, 16865, 16866, 16867, 16868, 16869, 16870, 16871, 16872, 16873, 16874]
def part6 : List ℕ := [16875, 16876, 16877, 16878, 16879, 16880, 16881, 16882, 16883, 16884, 16885, 16886, 16887, 16888, 16889, 16890]
def part7 : List ℕ := [16891, 16892, 16893, 16894, 16895, 16896, 16897, 16898, 16899, 16900, 16901, 16902, 16903, 16904, 16905, 16906]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 16779 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 16779 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 16779 16907 := isem_of_all desc 28897 16779 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_16779
