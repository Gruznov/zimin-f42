import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_14359`: parents 14359 … 14486

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 14359 14487` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_14359
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨20410, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨20411, by decide⟩, .live ⟨20412, by decide⟩),
  (.live ⟨20413, by decide⟩, .live ⟨20414, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨20415, by decide⟩),
  (.live ⟨20416, by decide⟩, .live ⟨20417, by decide⟩),
  (.live ⟨20418, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨20419, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨20420, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨20421, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨20422, by decide⟩),
  (.live ⟨20423, by decide⟩, .live ⟨20424, by decide⟩),
  (.live ⟨20425, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨20426, by decide⟩, .live ⟨20427, by decide⟩),
  (.live ⟨20428, by decide⟩, .live ⟨20429, by decide⟩),
  (.live ⟨20430, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨20431, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨20432, by decide⟩, .live ⟨20433, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨20434, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨20435, by decide⟩),
  (.live ⟨20436, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨20437, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨20438, by decide⟩, .live ⟨20439, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨20440, by decide⟩),
  (.live ⟨20441, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨20442, by decide⟩, .live ⟨20443, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨20444, by decide⟩),
  (.live ⟨20445, by decide⟩, .live ⟨20446, by decide⟩),
  (.live ⟨20447, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.live ⟨20448, by decide⟩, .live ⟨20449, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨20450, by decide⟩),
  (.live ⟨20451, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨20452, by decide⟩, .live ⟨20453, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,false], .live ⟨20454, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨20455, by decide⟩),
  (.live ⟨20456, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨20457, by decide⟩, .live ⟨20458, by decide⟩),
  (.live ⟨20459, by decide⟩, .live ⟨20460, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,false], .live ⟨20461, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨20462, by decide⟩),
  (.live ⟨20463, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨20464, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨20465, by decide⟩, .live ⟨20466, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨20467, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨20468, by decide⟩),
  (.live ⟨20469, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨20470, by decide⟩, .live ⟨20471, by decide⟩),
  (.live ⟨20472, by decide⟩, .live ⟨20473, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨20474, by decide⟩),
  (.live ⟨20475, by decide⟩, .live ⟨20476, by decide⟩),
  (.live ⟨20477, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨20478, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨20479, by decide⟩),
  (.live ⟨20480, by decide⟩, .live ⟨20481, by decide⟩),
  (.live ⟨20482, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨20483, by decide⟩, .live ⟨20484, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨20485, by decide⟩),
  (.live ⟨20486, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨20487, by decide⟩, .live ⟨20488, by decide⟩),
  (.live ⟨20489, by decide⟩, .live ⟨20490, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨20491, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨20492, by decide⟩),
  (.live ⟨20493, by decide⟩, .live ⟨20494, by decide⟩),
  (.live ⟨20495, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨20496, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨20497, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨20498, by decide⟩),
  (.live ⟨20499, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨20500, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨20501, by decide⟩),
  (.live ⟨20502, by decide⟩, .live ⟨20503, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨20504, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨20505, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨20506, by decide⟩),
  (.live ⟨20507, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨20508, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨20509, by decide⟩, .live ⟨20510, by decide⟩),
  (.live ⟨20511, by decide⟩, .live ⟨20512, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨20513, by decide⟩),
  (.live ⟨20514, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨20515, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨20516, by decide⟩, .live ⟨20517, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨20518, by decide⟩),
  (.live ⟨20519, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨20520, by decide⟩, .live ⟨20521, by decide⟩),
  (.live ⟨20522, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨20523, by decide⟩, .live ⟨20524, by decide⟩),
  (.live ⟨20525, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,true,false], .live ⟨20526, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨20527, by decide⟩),
  (.live ⟨20528, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨20529, by decide⟩, .live ⟨20530, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨20531, by decide⟩),
  (.live ⟨20532, by decide⟩, .live ⟨20533, by decide⟩),
  (.live ⟨20534, by decide⟩, .live ⟨20535, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨20536, by decide⟩),
  (.live ⟨20537, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨20538, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨20539, by decide⟩),
  (.live ⟨20540, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨20541, by decide⟩, .live ⟨20542, by decide⟩),
  (.live ⟨20543, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨20544, by decide⟩, .live ⟨20545, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨20546, by decide⟩),
  (.live ⟨20547, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨20548, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨20549, by decide⟩),
  (.live ⟨20550, by decide⟩, .live ⟨20551, by decide⟩),
  (.live ⟨20552, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨20553, by decide⟩, .live ⟨20554, by decide⟩),
  (.live ⟨20555, by decide⟩, .live ⟨20556, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨20557, by decide⟩),
  (.live ⟨20558, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨20559, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨20560, by decide⟩, .live ⟨20561, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨20562, by decide⟩),
  (.live ⟨20563, by decide⟩, .live ⟨20564, by decide⟩),
  (.live ⟨20565, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨20566, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨20567, by decide⟩, .live ⟨20568, by decide⟩),
  (.live ⟨20569, by decide⟩, .live ⟨20570, by decide⟩),
  (.live ⟨20571, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨20572, by decide⟩, .live ⟨20573, by decide⟩),
  (.live ⟨20574, by decide⟩, .live ⟨20575, by decide⟩),
  (.live ⟨20576, by decide⟩, .live ⟨20577, by decide⟩),
  (.live ⟨20578, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 14359) (.missing, .missing)
def part0 : List ℕ := [14359, 14360, 14361, 14362, 14363, 14364, 14365, 14366, 14367, 14368, 14369, 14370, 14371, 14372, 14373, 14374]
def part1 : List ℕ := [14375, 14376, 14377, 14378, 14379, 14380, 14381, 14382, 14383, 14384, 14385, 14386, 14387, 14388, 14389, 14390]
def part2 : List ℕ := [14391, 14392, 14393, 14394, 14395, 14396, 14397, 14398, 14399, 14400, 14401, 14402, 14403, 14404, 14405, 14406]
def part3 : List ℕ := [14407, 14408, 14409, 14410, 14411, 14412, 14413, 14414, 14415, 14416, 14417, 14418, 14419, 14420, 14421, 14422]
def part4 : List ℕ := [14423, 14424, 14425, 14426, 14427, 14428, 14429, 14430, 14431, 14432, 14433, 14434, 14435, 14436, 14437, 14438]
def part5 : List ℕ := [14439, 14440, 14441, 14442, 14443, 14444, 14445, 14446, 14447, 14448, 14449, 14450, 14451, 14452, 14453, 14454]
def part6 : List ℕ := [14455, 14456, 14457, 14458, 14459, 14460, 14461, 14462, 14463, 14464, 14465, 14466, 14467, 14468, 14469, 14470]
def part7 : List ℕ := [14471, 14472, 14473, 14474, 14475, 14476, 14477, 14478, 14479, 14480, 14481, 14482, 14483, 14484, 14485, 14486]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 14359 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 14359 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 14359 14487 := isem_of_all desc 21353 14359 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_14359
