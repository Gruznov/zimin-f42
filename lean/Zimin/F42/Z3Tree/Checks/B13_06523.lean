import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_06523`: parents 6523 … 6650

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 6523 6651` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_06523
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨10003, by decide⟩, .live ⟨10004, by decide⟩),
  (.live ⟨10005, by decide⟩, .live ⟨10006, by decide⟩),
  (.live ⟨10007, by decide⟩, .live ⟨10008, by decide⟩),
  (.live ⟨10009, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨10010, by decide⟩),
  (.live ⟨10011, by decide⟩, .live ⟨10012, by decide⟩),
  (.live ⟨10013, by decide⟩, .live ⟨10014, by decide⟩),
  (.live ⟨10015, by decide⟩, .live ⟨10016, by decide⟩),
  (.live ⟨10017, by decide⟩, .live ⟨10018, by decide⟩),
  (.live ⟨10019, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨10020, by decide⟩),
  (.live ⟨10021, by decide⟩, .live ⟨10022, by decide⟩),
  (.live ⟨10023, by decide⟩, .live ⟨10024, by decide⟩),
  (.live ⟨10025, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨10026, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨10027, by decide⟩),
  (.live ⟨10028, by decide⟩, .live ⟨10029, by decide⟩),
  (.live ⟨10030, by decide⟩, .live ⟨10031, by decide⟩),
  (.live ⟨10032, by decide⟩, .live ⟨10033, by decide⟩),
  (.live ⟨10034, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨10035, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨10036, by decide⟩),
  (.live ⟨10037, by decide⟩, .live ⟨10038, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨10039, by decide⟩),
  (.live ⟨10040, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨10041, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨10042, by decide⟩),
  (.live ⟨10043, by decide⟩, .live ⟨10044, by decide⟩),
  (.live ⟨10045, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨10046, by decide⟩),
  (.live ⟨10047, by decide⟩, .live ⟨10048, by decide⟩),
  (.live ⟨10049, by decide⟩, .live ⟨10050, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨10051, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨10052, by decide⟩),
  (.live ⟨10053, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨10054, by decide⟩, .live ⟨10055, by decide⟩),
  (.live ⟨10056, by decide⟩, .live ⟨10057, by decide⟩),
  (.live ⟨10058, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.live ⟨10059, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨10060, by decide⟩),
  (.live ⟨10061, by decide⟩, .live ⟨10062, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨10063, by decide⟩),
  (.live ⟨10064, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨10065, by decide⟩, .live ⟨10066, by decide⟩),
  (.live ⟨10067, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨10068, by decide⟩, .live ⟨10069, by decide⟩),
  (.live ⟨10070, by decide⟩, .live ⟨10071, by decide⟩),
  (.live ⟨10072, by decide⟩, .live ⟨10073, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨10074, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨10075, by decide⟩, .live ⟨10076, by decide⟩),
  (.live ⟨10077, by decide⟩, .live ⟨10078, by decide⟩),
  (.live ⟨10079, by decide⟩, .live ⟨10080, by decide⟩),
  (.live ⟨10081, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨10082, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨10083, by decide⟩, .live ⟨10084, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨10085, by decide⟩),
  (.live ⟨10086, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨10087, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨10088, by decide⟩),
  (.live ⟨10089, by decide⟩, .live ⟨10090, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨10091, by decide⟩),
  (.live ⟨10092, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨10093, by decide⟩, .live ⟨10094, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨10095, by decide⟩),
  (.live ⟨10096, by decide⟩, .live ⟨10097, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨10098, by decide⟩),
  (.live ⟨10099, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨10100, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨10101, by decide⟩, .live ⟨10102, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨10103, by decide⟩),
  (.live ⟨10104, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨10105, by decide⟩),
  (.live ⟨10106, by decide⟩, .live ⟨10107, by decide⟩),
  (.live ⟨10108, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨10109, by decide⟩),
  (.live ⟨10110, by decide⟩, .live ⟨10111, by decide⟩),
  (.live ⟨10112, by decide⟩, .live ⟨10113, by decide⟩),
  (.live ⟨10114, by decide⟩, .live ⟨10115, by decide⟩),
  (.live ⟨10116, by decide⟩, .live ⟨10117, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨10118, by decide⟩),
  (.live ⟨10119, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨10120, by decide⟩, .live ⟨10121, by decide⟩),
  (.live ⟨10122, by decide⟩, .live ⟨10123, by decide⟩),
  (.live ⟨10124, by decide⟩, .live ⟨10125, by decide⟩),
  (.live ⟨10126, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨10127, by decide⟩),
  (.live ⟨10128, by decide⟩, .live ⟨10129, by decide⟩),
  (.live ⟨10130, by decide⟩, .live ⟨10131, by decide⟩),
  (.live ⟨10132, by decide⟩, .live ⟨10133, by decide⟩),
  (.live ⟨10134, by decide⟩, .live ⟨10135, by decide⟩),
  (.live ⟨10136, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨10137, by decide⟩),
  (.live ⟨10138, by decide⟩, .live ⟨10139, by decide⟩),
  (.live ⟨10140, by decide⟩, .live ⟨10141, by decide⟩),
  (.live ⟨10142, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨10143, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨10144, by decide⟩),
  (.live ⟨10145, by decide⟩, .live ⟨10146, by decide⟩),
  (.live ⟨10147, by decide⟩, .live ⟨10148, by decide⟩),
  (.live ⟨10149, by decide⟩, .live ⟨10150, by decide⟩),
  (.live ⟨10151, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨10152, by decide⟩, .live ⟨10153, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨10154, by decide⟩),
  (.live ⟨10155, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨10156, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨10157, by decide⟩),
  (.live ⟨10158, by decide⟩, .live ⟨10159, by decide⟩),
  (.live ⟨10160, by decide⟩, .live ⟨10161, by decide⟩),
  (.live ⟨10162, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨10163, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨10164, by decide⟩),
  (.live ⟨10165, by decide⟩, .live ⟨10166, by decide⟩),
  (.live ⟨10167, by decide⟩, .live ⟨10168, by decide⟩),
  (.live ⟨10169, by decide⟩, .live ⟨10170, by decide⟩),
  (.live ⟨10171, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨10172, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨10173, by decide⟩, .live ⟨10174, by decide⟩),
  (.live ⟨10175, by decide⟩, .live ⟨10176, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨10177, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨10178, by decide⟩),
  (.live ⟨10179, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨10180, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨10181, by decide⟩, .live ⟨10182, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 6523 < data.size then data[k - 6523]'h else (.missing, .missing)
def part0 : List ℕ := [6523, 6524, 6525, 6526, 6527, 6528, 6529, 6530, 6531, 6532, 6533, 6534, 6535, 6536, 6537, 6538]
def part1 : List ℕ := [6539, 6540, 6541, 6542, 6543, 6544, 6545, 6546, 6547, 6548, 6549, 6550, 6551, 6552, 6553, 6554]
def part2 : List ℕ := [6555, 6556, 6557, 6558, 6559, 6560, 6561, 6562, 6563, 6564, 6565, 6566, 6567, 6568, 6569, 6570]
def part3 : List ℕ := [6571, 6572, 6573, 6574, 6575, 6576, 6577, 6578, 6579, 6580, 6581, 6582, 6583, 6584, 6585, 6586]
def part4 : List ℕ := [6587, 6588, 6589, 6590, 6591, 6592, 6593, 6594, 6595, 6596, 6597, 6598, 6599, 6600, 6601, 6602]
def part5 : List ℕ := [6603, 6604, 6605, 6606, 6607, 6608, 6609, 6610, 6611, 6612, 6613, 6614, 6615, 6616, 6617, 6618]
def part6 : List ℕ := [6619, 6620, 6621, 6622, 6623, 6624, 6625, 6626, 6627, 6628, 6629, 6630, 6631, 6632, 6633, 6634]
def part7 : List ℕ := [6635, 6636, 6637, 6638, 6639, 6640, 6641, 6642, 6643, 6644, 6645, 6646, 6647, 6648, 6649, 6650]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 6523 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 6523 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 6523 6651 := isem_of_all desc 10263 6523 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_06523
