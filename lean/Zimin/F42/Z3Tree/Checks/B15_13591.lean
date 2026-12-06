import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_13591`: parents 13591 … 13718

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 13591 13719` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_13591
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨19387, by decide⟩, .live ⟨19388, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨19389, by decide⟩),
  (.live ⟨19390, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨19391, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨19392, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨19393, by decide⟩, .live ⟨19394, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨19395, by decide⟩),
  (.live ⟨19396, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨19397, by decide⟩, .live ⟨19398, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨19399, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨19400, by decide⟩),
  (.live ⟨19401, by decide⟩, .live ⟨19402, by decide⟩),
  (.live ⟨19403, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨19404, by decide⟩, .live ⟨19405, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨19406, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨19407, by decide⟩, .live ⟨19408, by decide⟩),
  (.live ⟨19409, by decide⟩, .live ⟨19410, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨19411, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .live ⟨19412, by decide⟩),
  (.live ⟨19413, by decide⟩, .live ⟨19414, by decide⟩),
  (.live ⟨19415, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨19416, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨19417, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨19418, by decide⟩, .live ⟨19419, by decide⟩),
  (.live ⟨19420, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨19421, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨19422, by decide⟩, .live ⟨19423, by decide⟩),
  (.live ⟨19424, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨19425, by decide⟩, .live ⟨19426, by decide⟩),
  (.live ⟨19427, by decide⟩, .live ⟨19428, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨19429, by decide⟩),
  (.live ⟨19430, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨19431, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨19432, by decide⟩, .live ⟨19433, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨19434, by decide⟩),
  (.live ⟨19435, by decide⟩, .live ⟨19436, by decide⟩),
  (.live ⟨19437, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨19438, by decide⟩, .live ⟨19439, by decide⟩),
  (.live ⟨19440, by decide⟩, .live ⟨19441, by decide⟩),
  (.live ⟨19442, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨19443, by decide⟩, .live ⟨19444, by decide⟩),
  (.live ⟨19445, by decide⟩, .live ⟨19446, by decide⟩),
  (.live ⟨19447, by decide⟩, .live ⟨19448, by decide⟩),
  (.live ⟨19449, by decide⟩, .live ⟨19450, by decide⟩),
  (.live ⟨19451, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨19452, by decide⟩, .live ⟨19453, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨19454, by decide⟩),
  (.live ⟨19455, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨19456, by decide⟩, .live ⟨19457, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,false], .live ⟨19458, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨19459, by decide⟩),
  (.live ⟨19460, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨19461, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨19462, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨19463, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,false,true,true,false], .live ⟨19464, by decide⟩),
  (.live ⟨19465, by decide⟩, .live ⟨19466, by decide⟩),
  (.live ⟨19467, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨19468, by decide⟩, .live ⟨19469, by decide⟩),
  (.live ⟨19470, by decide⟩, .live ⟨19471, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨19472, by decide⟩),
  (.live ⟨19473, by decide⟩, .live ⟨19474, by decide⟩),
  (.live ⟨19475, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨19476, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨19477, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨19478, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨19479, by decide⟩),
  (.live ⟨19480, by decide⟩, .live ⟨19481, by decide⟩),
  (.live ⟨19482, by decide⟩, .live ⟨19483, by decide⟩),
  (.live ⟨19484, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨19485, by decide⟩, .live ⟨19486, by decide⟩),
  (.live ⟨19487, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,true,false], .live ⟨19488, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨19489, by decide⟩),
  (.live ⟨19490, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨19491, by decide⟩, .live ⟨19492, by decide⟩),
  (.live ⟨19493, by decide⟩, .live ⟨19494, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨19495, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .live ⟨19496, by decide⟩),
  (.live ⟨19497, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨19498, by decide⟩, .live ⟨19499, by decide⟩),
  (.live ⟨19500, by decide⟩, .live ⟨19501, by decide⟩),
  (.live ⟨19502, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨19503, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨19504, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨19505, by decide⟩, .live ⟨19506, by decide⟩),
  (.live ⟨19507, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨19508, by decide⟩),
  (.live ⟨19509, by decide⟩, .live ⟨19510, by decide⟩),
  (.live ⟨19511, by decide⟩, .live ⟨19512, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨19513, by decide⟩),
  (.live ⟨19514, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨19515, by decide⟩),
  (.live ⟨19516, by decide⟩, .live ⟨19517, by decide⟩),
  (.live ⟨19518, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨19519, by decide⟩),
  (.live ⟨19520, by decide⟩, .live ⟨19521, by decide⟩),
  (.live ⟨19522, by decide⟩, .live ⟨19523, by decide⟩),
  (.live ⟨19524, by decide⟩, .live ⟨19525, by decide⟩),
  (.live ⟨19526, by decide⟩, .live ⟨19527, by decide⟩),
  (.live ⟨19528, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨19529, by decide⟩, .live ⟨19530, by decide⟩),
  (.live ⟨19531, by decide⟩, .live ⟨19532, by decide⟩),
  (.live ⟨19533, by decide⟩, .live ⟨19534, by decide⟩),
  (.live ⟨19535, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨19536, by decide⟩, .live ⟨19537, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨19538, by decide⟩),
  (.live ⟨19539, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨19540, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨19541, by decide⟩, .live ⟨19542, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨19543, by decide⟩),
  (.live ⟨19544, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨19545, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨19546, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨19547, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨19548, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 13591) (.missing, .missing)
def part0 : List ℕ := [13591, 13592, 13593, 13594, 13595, 13596, 13597, 13598, 13599, 13600, 13601, 13602, 13603, 13604, 13605, 13606]
def part1 : List ℕ := [13607, 13608, 13609, 13610, 13611, 13612, 13613, 13614, 13615, 13616, 13617, 13618, 13619, 13620, 13621, 13622]
def part2 : List ℕ := [13623, 13624, 13625, 13626, 13627, 13628, 13629, 13630, 13631, 13632, 13633, 13634, 13635, 13636, 13637, 13638]
def part3 : List ℕ := [13639, 13640, 13641, 13642, 13643, 13644, 13645, 13646, 13647, 13648, 13649, 13650, 13651, 13652, 13653, 13654]
def part4 : List ℕ := [13655, 13656, 13657, 13658, 13659, 13660, 13661, 13662, 13663, 13664, 13665, 13666, 13667, 13668, 13669, 13670]
def part5 : List ℕ := [13671, 13672, 13673, 13674, 13675, 13676, 13677, 13678, 13679, 13680, 13681, 13682, 13683, 13684, 13685, 13686]
def part6 : List ℕ := [13687, 13688, 13689, 13690, 13691, 13692, 13693, 13694, 13695, 13696, 13697, 13698, 13699, 13700, 13701, 13702]
def part7 : List ℕ := [13703, 13704, 13705, 13706, 13707, 13708, 13709, 13710, 13711, 13712, 13713, 13714, 13715, 13716, 13717, 13718]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 13591 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 13591 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 13591 13719 := isem_of_all desc 21353 13591 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_13591
