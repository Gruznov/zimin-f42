import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_44771`: parents 44771 … 44898

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 44771 44899` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_44771
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨53381, by decide⟩, .live ⟨53382, by decide⟩),
  (.live ⟨53383, by decide⟩, .live ⟨53384, by decide⟩),
  (.live ⟨53385, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨53386, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .live ⟨53387, by decide⟩),
  (.live ⟨53388, by decide⟩, .live ⟨53389, by decide⟩),
  (.live ⟨53390, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨53391, by decide⟩, .live ⟨53392, by decide⟩),
  (.live ⟨53393, by decide⟩, .live ⟨53394, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨53395, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,false], .live ⟨53396, by decide⟩),
  (.live ⟨53397, by decide⟩, .live ⟨53398, by decide⟩),
  (.live ⟨53399, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨53400, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨53401, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨53402, by decide⟩, .live ⟨53403, by decide⟩),
  (.live ⟨53404, by decide⟩, .live ⟨53405, by decide⟩),
  (.live ⟨53406, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨53407, by decide⟩, .live ⟨53408, by decide⟩),
  (.live ⟨53409, by decide⟩, .live ⟨53410, by decide⟩),
  (.live ⟨53411, by decide⟩, .live ⟨53412, by decide⟩),
  (.live ⟨53413, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨53414, by decide⟩, .live ⟨53415, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨53416, by decide⟩, .live ⟨53417, by decide⟩),
  (.live ⟨53418, by decide⟩, .live ⟨53419, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨53420, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53421, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨53422, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨53423, by decide⟩, .live ⟨53424, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨53425, by decide⟩),
  (.live ⟨53426, by decide⟩, .live ⟨53427, by decide⟩),
  (.live ⟨53428, by decide⟩, .live ⟨53429, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨53430, by decide⟩, .live ⟨53431, by decide⟩),
  (.live ⟨53432, by decide⟩, .live ⟨53433, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨53434, by decide⟩, .live ⟨53435, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨53436, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨53437, by decide⟩, .live ⟨53438, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53439, by decide⟩),
  (.live ⟨53440, by decide⟩, .live ⟨53441, by decide⟩),
  (.live ⟨53442, by decide⟩, .live ⟨53443, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨53444, by decide⟩, .live ⟨53445, by decide⟩),
  (.live ⟨53446, by decide⟩, .live ⟨53447, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨53448, by decide⟩),
  (.live ⟨53449, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨53450, by decide⟩, .live ⟨53451, by decide⟩),
  (.live ⟨53452, by decide⟩, .live ⟨53453, by decide⟩),
  (.live ⟨53454, by decide⟩, .live ⟨53455, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨53456, by decide⟩, .live ⟨53457, by decide⟩),
  (.live ⟨53458, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨53459, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨53460, by decide⟩, .live ⟨53461, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨53462, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨53463, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨53464, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨53465, by decide⟩, .live ⟨53466, by decide⟩),
  (.live ⟨53467, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨53468, by decide⟩, .live ⟨53469, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨53470, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨53471, by decide⟩, .live ⟨53472, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨53473, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨53474, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨53475, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53476, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨53477, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨53478, by decide⟩, .live ⟨53479, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨53480, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨53481, by decide⟩, .live ⟨53482, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨53483, by decide⟩),
  (.live ⟨53484, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨53485, by decide⟩, .live ⟨53486, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨53487, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨53488, by decide⟩, .live ⟨53489, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨53490, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨53491, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨53492, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨53493, by decide⟩),
  (.live ⟨53494, by decide⟩, .live ⟨53495, by decide⟩),
  (.live ⟨53496, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨53497, by decide⟩, .live ⟨53498, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨53499, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨53500, by decide⟩, .live ⟨53501, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨53502, by decide⟩),
  (.live ⟨53503, by decide⟩, .live ⟨53504, by decide⟩),
  (.live ⟨53505, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨53506, by decide⟩, .live ⟨53507, by decide⟩),
  (.live ⟨53508, by decide⟩, .live ⟨53509, by decide⟩),
  (.live ⟨53510, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨53511, by decide⟩, .live ⟨53512, by decide⟩),
  (.live ⟨53513, by decide⟩, .live ⟨53514, by decide⟩),
  (.live ⟨53515, by decide⟩, .live ⟨53516, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,false,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,false,false,false,false,false,false,true,false,false,true]),
  (.live ⟨53517, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,false,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨53518, by decide⟩, .live ⟨53519, by decide⟩),
  (.live ⟨53520, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 44771) (.missing, .missing)
def part0 : List ℕ := [44771, 44772, 44773, 44774, 44775, 44776, 44777, 44778, 44779, 44780, 44781, 44782, 44783, 44784, 44785, 44786]
def part1 : List ℕ := [44787, 44788, 44789, 44790, 44791, 44792, 44793, 44794, 44795, 44796, 44797, 44798, 44799, 44800, 44801, 44802]
def part2 : List ℕ := [44803, 44804, 44805, 44806, 44807, 44808, 44809, 44810, 44811, 44812, 44813, 44814, 44815, 44816, 44817, 44818]
def part3 : List ℕ := [44819, 44820, 44821, 44822, 44823, 44824, 44825, 44826, 44827, 44828, 44829, 44830, 44831, 44832, 44833, 44834]
def part4 : List ℕ := [44835, 44836, 44837, 44838, 44839, 44840, 44841, 44842, 44843, 44844, 44845, 44846, 44847, 44848, 44849, 44850]
def part5 : List ℕ := [44851, 44852, 44853, 44854, 44855, 44856, 44857, 44858, 44859, 44860, 44861, 44862, 44863, 44864, 44865, 44866]
def part6 : List ℕ := [44867, 44868, 44869, 44870, 44871, 44872, 44873, 44874, 44875, 44876, 44877, 44878, 44879, 44880, 44881, 44882]
def part7 : List ℕ := [44883, 44884, 44885, 44886, 44887, 44888, 44889, 44890, 44891, 44892, 44893, 44894, 44895, 44896, 44897, 44898]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 44771 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 44771 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 44771 44899 := isem_of_all desc 54811 44771 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_44771
