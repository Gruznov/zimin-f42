import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_19339`: parents 19339 … 19466

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 19339 19467` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_19339
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,false,false,true,true,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨26456, by decide⟩),
  (.live ⟨26457, by decide⟩, .live ⟨26458, by decide⟩),
  (.live ⟨26459, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨26460, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨26461, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,true,false,false,true,false], .live ⟨26462, by decide⟩),
  (.live ⟨26463, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨26464, by decide⟩, .live ⟨26465, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,false,true,false], .live ⟨26466, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨26467, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨26468, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨26469, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨26470, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,true,false,false,true,false], .live ⟨26471, by decide⟩),
  (.live ⟨26472, by decide⟩, .live ⟨26473, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨26474, by decide⟩),
  (.live ⟨26475, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨26476, by decide⟩),
  (.live ⟨26477, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨26478, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨26479, by decide⟩),
  (.live ⟨26480, by decide⟩, .live ⟨26481, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨26482, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨26483, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨26484, by decide⟩),
  (.live ⟨26485, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨26486, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨26487, by decide⟩, .live ⟨26488, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨26489, by decide⟩),
  (.live ⟨26490, by decide⟩, .live ⟨26491, by decide⟩),
  (.live ⟨26492, by decide⟩, .live ⟨26493, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨26494, by decide⟩),
  (.live ⟨26495, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨26496, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨26497, by decide⟩),
  (.live ⟨26498, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨26499, by decide⟩, .live ⟨26500, by decide⟩),
  (.live ⟨26501, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨26502, by decide⟩, .live ⟨26503, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨26504, by decide⟩),
  (.live ⟨26505, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨26506, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨26507, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨26508, by decide⟩, .live ⟨26509, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨26510, by decide⟩),
  (.live ⟨26511, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨26512, by decide⟩, .live ⟨26513, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨26514, by decide⟩),
  (.live ⟨26515, by decide⟩, .live ⟨26516, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨26517, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨26518, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨26519, by decide⟩, .live ⟨26520, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨26521, by decide⟩),
  (.live ⟨26522, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨26523, by decide⟩, .live ⟨26524, by decide⟩),
  (.live ⟨26525, by decide⟩, .live ⟨26526, by decide⟩),
  (.live ⟨26527, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨26528, by decide⟩, .live ⟨26529, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨26530, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨26531, by decide⟩, .live ⟨26532, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨26533, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨26534, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨26535, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨26536, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false], .live ⟨26537, by decide⟩),
  (.live ⟨26538, by decide⟩, .live ⟨26539, by decide⟩),
  (.live ⟨26540, by decide⟩, .live ⟨26541, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨26542, by decide⟩),
  (.live ⟨26543, by decide⟩, .live ⟨26544, by decide⟩),
  (.live ⟨26545, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨26546, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨26547, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨26548, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨26549, by decide⟩, .live ⟨26550, by decide⟩),
  (.live ⟨26551, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨26552, by decide⟩, .live ⟨26553, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨26554, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨26555, by decide⟩, .live ⟨26556, by decide⟩),
  (.live ⟨26557, by decide⟩, .live ⟨26558, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨26559, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .live ⟨26560, by decide⟩),
  (.live ⟨26561, by decide⟩, .live ⟨26562, by decide⟩),
  (.live ⟨26563, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨26564, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨26565, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨26566, by decide⟩, .live ⟨26567, by decide⟩),
  (.live ⟨26568, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨26569, by decide⟩),
  (.live ⟨26570, by decide⟩, .live ⟨26571, by decide⟩),
  (.live ⟨26572, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨26573, by decide⟩, .live ⟨26574, by decide⟩),
  (.live ⟨26575, by decide⟩, .live ⟨26576, by decide⟩),
  (.live ⟨26577, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨26578, by decide⟩, .live ⟨26579, by decide⟩),
  (.live ⟨26580, by decide⟩, .live ⟨26581, by decide⟩),
  (.live ⟨26582, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨26583, by decide⟩, .live ⟨26584, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨26585, by decide⟩),
  (.live ⟨26586, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨26587, by decide⟩, .live ⟨26588, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,false], .live ⟨26589, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨26590, by decide⟩),
  (.live ⟨26591, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨26592, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,false], .live ⟨26593, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨26594, by decide⟩),
  (.live ⟨26595, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨26596, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨26597, by decide⟩),
  (.live ⟨26598, by decide⟩, .live ⟨26599, by decide⟩),
  (.live ⟨26600, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨26601, by decide⟩, .live ⟨26602, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 19339) (.missing, .missing)
def part0 : List ℕ := [19339, 19340, 19341, 19342, 19343, 19344, 19345, 19346, 19347, 19348, 19349, 19350, 19351, 19352, 19353, 19354]
def part1 : List ℕ := [19355, 19356, 19357, 19358, 19359, 19360, 19361, 19362, 19363, 19364, 19365, 19366, 19367, 19368, 19369, 19370]
def part2 : List ℕ := [19371, 19372, 19373, 19374, 19375, 19376, 19377, 19378, 19379, 19380, 19381, 19382, 19383, 19384, 19385, 19386]
def part3 : List ℕ := [19387, 19388, 19389, 19390, 19391, 19392, 19393, 19394, 19395, 19396, 19397, 19398, 19399, 19400, 19401, 19402]
def part4 : List ℕ := [19403, 19404, 19405, 19406, 19407, 19408, 19409, 19410, 19411, 19412, 19413, 19414, 19415, 19416, 19417, 19418]
def part5 : List ℕ := [19419, 19420, 19421, 19422, 19423, 19424, 19425, 19426, 19427, 19428, 19429, 19430, 19431, 19432, 19433, 19434]
def part6 : List ℕ := [19435, 19436, 19437, 19438, 19439, 19440, 19441, 19442, 19443, 19444, 19445, 19446, 19447, 19448, 19449, 19450]
def part7 : List ℕ := [19451, 19452, 19453, 19454, 19455, 19456, 19457, 19458, 19459, 19460, 19461, 19462, 19463, 19464, 19465, 19466]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 19339 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 19339 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 19339 19467 := isem_of_all desc 28897 19339 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_19339
