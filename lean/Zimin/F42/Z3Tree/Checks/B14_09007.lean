import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_09007`: parents 9007 … 9134

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 9007 9135` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_09007
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨13406, by decide⟩, .live ⟨13407, by decide⟩),
  (.live ⟨13408, by decide⟩, .live ⟨13409, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨13410, by decide⟩),
  (.live ⟨13411, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨13412, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨13413, by decide⟩, .live ⟨13414, by decide⟩),
  (.live ⟨13415, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨13416, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨13417, by decide⟩, .live ⟨13418, by decide⟩),
  (.live ⟨13419, by decide⟩, .live ⟨13420, by decide⟩),
  (.live ⟨13421, by decide⟩, .live ⟨13422, by decide⟩),
  (.live ⟨13423, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨13424, by decide⟩, .live ⟨13425, by decide⟩),
  (.live ⟨13426, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨13427, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨13428, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false,true]⟩ [true,false,false,true,true,true,true,true,true,false,true,true,false,false,true]),
  (.live ⟨13429, by decide⟩, .live ⟨13430, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,false,true,true,false,false,true,false], .live ⟨13431, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨13432, by decide⟩),
  (.live ⟨13433, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨13434, by decide⟩, .live ⟨13435, by decide⟩),
  (.live ⟨13436, by decide⟩, .live ⟨13437, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,false,false,true,false], .live ⟨13438, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨13439, by decide⟩),
  (.live ⟨13440, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨13441, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨13442, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨13443, by decide⟩, .live ⟨13444, by decide⟩),
  (.live ⟨13445, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,false,false,true,false], .live ⟨13446, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨13447, by decide⟩),
  (.live ⟨13448, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨13449, by decide⟩),
  (.live ⟨13450, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨13451, by decide⟩, .live ⟨13452, by decide⟩),
  (.live ⟨13453, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨13454, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨13455, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨13456, by decide⟩),
  (.live ⟨13457, by decide⟩, .live ⟨13458, by decide⟩),
  (.live ⟨13459, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,false,true]),
  (.live ⟨13460, by decide⟩, .live ⟨13461, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨13462, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨13463, by decide⟩, .live ⟨13464, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨13465, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨13466, by decide⟩, .live ⟨13467, by decide⟩),
  (.live ⟨13468, by decide⟩, .live ⟨13469, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨13470, by decide⟩),
  (.live ⟨13471, by decide⟩, .live ⟨13472, by decide⟩),
  (.live ⟨13473, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨13474, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨13475, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,false,true,false], .live ⟨13476, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨13477, by decide⟩),
  (.live ⟨13478, by decide⟩, .live ⟨13479, by decide⟩),
  (.live ⟨13480, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,false,true,true]⟩ [true,false,true,false,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨13481, by decide⟩, .live ⟨13482, by decide⟩),
  (.live ⟨13483, by decide⟩, .live ⟨13484, by decide⟩),
  (.live ⟨13485, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨13486, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true,true,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨13487, by decide⟩, .live ⟨13488, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13489, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,false,true,false], .live ⟨13490, by decide⟩),
  (.live ⟨13491, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨13492, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,false,false,false,true]⟩ [true,false,true,false,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨13493, by decide⟩, .live ⟨13494, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,true,false], .live ⟨13495, by decide⟩),
  (.live ⟨13496, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨13497, by decide⟩, .live ⟨13498, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,true,false], .live ⟨13499, by decide⟩),
  (.live ⟨13500, by decide⟩, .live ⟨13501, by decide⟩),
  (.live ⟨13502, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,false,true]),
  (.live ⟨13503, by decide⟩, .live ⟨13504, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨13505, by decide⟩),
  (.live ⟨13506, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨13507, by decide⟩, .live ⟨13508, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,false], .live ⟨13509, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨13510, by decide⟩),
  (.live ⟨13511, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨13512, by decide⟩, .live ⟨13513, by decide⟩),
  (.live ⟨13514, by decide⟩, .live ⟨13515, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,false], .live ⟨13516, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨13517, by decide⟩),
  (.live ⟨13518, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨13519, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨13520, by decide⟩, .live ⟨13521, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨13522, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨13523, by decide⟩),
  (.live ⟨13524, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨13525, by decide⟩, .live ⟨13526, by decide⟩),
  (.live ⟨13527, by decide⟩, .live ⟨13528, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨13529, by decide⟩),
  (.live ⟨13530, by decide⟩, .live ⟨13531, by decide⟩),
  (.live ⟨13532, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨13533, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨13534, by decide⟩),
  (.live ⟨13535, by decide⟩, .live ⟨13536, by decide⟩),
  (.live ⟨13537, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨13538, by decide⟩, .live ⟨13539, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨13540, by decide⟩),
  (.live ⟨13541, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨13542, by decide⟩, .live ⟨13543, by decide⟩),
  (.live ⟨13544, by decide⟩, .live ⟨13545, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨13546, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨13547, by decide⟩),
  (.live ⟨13548, by decide⟩, .live ⟨13549, by decide⟩),
  (.live ⟨13550, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨13551, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨13552, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨13553, by decide⟩),
  (.live ⟨13554, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨13555, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨13556, by decide⟩),
  (.live ⟨13557, by decide⟩, .live ⟨13558, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨13559, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13560, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨13561, by decide⟩),
  (.live ⟨13562, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨13563, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨13564, by decide⟩, .live ⟨13565, by decide⟩),
  (.live ⟨13566, by decide⟩, .live ⟨13567, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨13568, by decide⟩),
  (.live ⟨13569, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨13570, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨13571, by decide⟩, .live ⟨13572, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨13573, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 9007 < data.size then data[k - 9007]'h else (.missing, .missing)
def part0 : List ℕ := [9007, 9008, 9009, 9010, 9011, 9012, 9013, 9014, 9015, 9016, 9017, 9018, 9019, 9020, 9021, 9022]
def part1 : List ℕ := [9023, 9024, 9025, 9026, 9027, 9028, 9029, 9030, 9031, 9032, 9033, 9034, 9035, 9036, 9037, 9038]
def part2 : List ℕ := [9039, 9040, 9041, 9042, 9043, 9044, 9045, 9046, 9047, 9048, 9049, 9050, 9051, 9052, 9053, 9054]
def part3 : List ℕ := [9055, 9056, 9057, 9058, 9059, 9060, 9061, 9062, 9063, 9064, 9065, 9066, 9067, 9068, 9069, 9070]
def part4 : List ℕ := [9071, 9072, 9073, 9074, 9075, 9076, 9077, 9078, 9079, 9080, 9081, 9082, 9083, 9084, 9085, 9086]
def part5 : List ℕ := [9087, 9088, 9089, 9090, 9091, 9092, 9093, 9094, 9095, 9096, 9097, 9098, 9099, 9100, 9101, 9102]
def part6 : List ℕ := [9103, 9104, 9105, 9106, 9107, 9108, 9109, 9110, 9111, 9112, 9113, 9114, 9115, 9116, 9117, 9118]
def part7 : List ℕ := [9119, 9120, 9121, 9122, 9123, 9124, 9125, 9126, 9127, 9128, 9129, 9130, 9131, 9132, 9133, 9134]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 9007 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 9007 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 9007 9135 := isem_of_all desc 15115 9007 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_09007
