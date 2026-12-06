import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_09391`: parents 9391 … 9518

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 9391 9519` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_09391
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨13933, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨13934, by decide⟩, .live ⟨13935, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨13936, by decide⟩),
  (.live ⟨13937, by decide⟩, .live ⟨13938, by decide⟩),
  (.live ⟨13939, by decide⟩, .live ⟨13940, by decide⟩),
  (.live ⟨13941, by decide⟩, .live ⟨13942, by decide⟩),
  (.live ⟨13943, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨13944, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨13945, by decide⟩),
  (.live ⟨13946, by decide⟩, .live ⟨13947, by decide⟩),
  (.live ⟨13948, by decide⟩, .live ⟨13949, by decide⟩),
  (.live ⟨13950, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨13951, by decide⟩),
  (.live ⟨13952, by decide⟩, .live ⟨13953, by decide⟩),
  (.live ⟨13954, by decide⟩, .live ⟨13955, by decide⟩),
  (.live ⟨13956, by decide⟩, .live ⟨13957, by decide⟩),
  (.live ⟨13958, by decide⟩, .live ⟨13959, by decide⟩),
  (.live ⟨13960, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨13961, by decide⟩),
  (.live ⟨13962, by decide⟩, .live ⟨13963, by decide⟩),
  (.live ⟨13964, by decide⟩, .live ⟨13965, by decide⟩),
  (.live ⟨13966, by decide⟩, .live ⟨13967, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨13968, by decide⟩),
  (.live ⟨13969, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨13970, by decide⟩, .live ⟨13971, by decide⟩),
  (.live ⟨13972, by decide⟩, .live ⟨13973, by decide⟩),
  (.live ⟨13974, by decide⟩, .live ⟨13975, by decide⟩),
  (.live ⟨13976, by decide⟩, .live ⟨13977, by decide⟩),
  (.live ⟨13978, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨13979, by decide⟩),
  (.live ⟨13980, by decide⟩, .live ⟨13981, by decide⟩),
  (.live ⟨13982, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨13983, by decide⟩),
  (.live ⟨13984, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨13985, by decide⟩, .live ⟨13986, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨13987, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .live ⟨13988, by decide⟩),
  (.live ⟨13989, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨13990, by decide⟩, .live ⟨13991, by decide⟩),
  (.live ⟨13992, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨13993, by decide⟩, .live ⟨13994, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨13995, by decide⟩),
  (.live ⟨13996, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨13997, by decide⟩, .live ⟨13998, by decide⟩),
  (.live ⟨13999, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨14000, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .live ⟨14001, by decide⟩),
  (.live ⟨14002, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨14003, by decide⟩, .live ⟨14004, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨14005, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨14006, by decide⟩),
  (.live ⟨14007, by decide⟩, .live ⟨14008, by decide⟩),
  (.live ⟨14009, by decide⟩, .live ⟨14010, by decide⟩),
  (.live ⟨14011, by decide⟩, .live ⟨14012, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨14013, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨14014, by decide⟩, .live ⟨14015, by decide⟩),
  (.live ⟨14016, by decide⟩, .live ⟨14017, by decide⟩),
  (.live ⟨14018, by decide⟩, .live ⟨14019, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨14020, by decide⟩),
  (.live ⟨14021, by decide⟩, .live ⟨14022, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨14023, by decide⟩),
  (.live ⟨14024, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨14025, by decide⟩, .live ⟨14026, by decide⟩),
  (.live ⟨14027, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨14028, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨14029, by decide⟩),
  (.live ⟨14030, by decide⟩, .live ⟨14031, by decide⟩),
  (.live ⟨14032, by decide⟩, .live ⟨14033, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨14034, by decide⟩),
  (.live ⟨14035, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨14036, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨14037, by decide⟩, .live ⟨14038, by decide⟩),
  (.live ⟨14039, by decide⟩, .live ⟨14040, by decide⟩),
  (.live ⟨14041, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨14042, by decide⟩),
  (.live ⟨14043, by decide⟩, .live ⟨14044, by decide⟩),
  (.live ⟨14045, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨14046, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .live ⟨14047, by decide⟩),
  (.live ⟨14048, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨14049, by decide⟩, .live ⟨14050, by decide⟩),
  (.live ⟨14051, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨14052, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨14053, by decide⟩),
  (.live ⟨14054, by decide⟩, .live ⟨14055, by decide⟩),
  (.live ⟨14056, by decide⟩, .live ⟨14057, by decide⟩),
  (.live ⟨14058, by decide⟩, .live ⟨14059, by decide⟩),
  (.live ⟨14060, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨14061, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨14062, by decide⟩),
  (.live ⟨14063, by decide⟩, .live ⟨14064, by decide⟩),
  (.live ⟨14065, by decide⟩, .live ⟨14066, by decide⟩),
  (.live ⟨14067, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .live ⟨14068, by decide⟩),
  (.live ⟨14069, by decide⟩, .live ⟨14070, by decide⟩),
  (.live ⟨14071, by decide⟩, .live ⟨14072, by decide⟩),
  (.live ⟨14073, by decide⟩, .live ⟨14074, by decide⟩),
  (.live ⟨14075, by decide⟩, .live ⟨14076, by decide⟩),
  (.live ⟨14077, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨14078, by decide⟩, .live ⟨14079, by decide⟩),
  (.live ⟨14080, by decide⟩, .live ⟨14081, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,false], .live ⟨14082, by decide⟩),
  (.live ⟨14083, by decide⟩, .live ⟨14084, by decide⟩),
  (.live ⟨14085, by decide⟩, .live ⟨14086, by decide⟩),
  (.live ⟨14087, by decide⟩, .live ⟨14088, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,false], .live ⟨14089, by decide⟩),
  (.live ⟨14090, by decide⟩, .live ⟨14091, by decide⟩),
  (.live ⟨14092, by decide⟩, .live ⟨14093, by decide⟩),
  (.live ⟨14094, by decide⟩, .live ⟨14095, by decide⟩),
  (.live ⟨14096, by decide⟩, .live ⟨14097, by decide⟩),
  (.live ⟨14098, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,false], .live ⟨14099, by decide⟩),
  (.live ⟨14100, by decide⟩, .live ⟨14101, by decide⟩),
  (.live ⟨14102, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨14103, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨14104, by decide⟩),
  (.live ⟨14105, by decide⟩, .live ⟨14106, by decide⟩),
  (.live ⟨14107, by decide⟩, .live ⟨14108, by decide⟩),
  (.live ⟨14109, by decide⟩, .live ⟨14110, by decide⟩),
  (.live ⟨14111, by decide⟩, .live ⟨14112, by decide⟩),
  (.live ⟨14113, by decide⟩, .live ⟨14114, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 9391 < data.size then data[k - 9391]'h else (.missing, .missing)
def part0 : List ℕ := [9391, 9392, 9393, 9394, 9395, 9396, 9397, 9398, 9399, 9400, 9401, 9402, 9403, 9404, 9405, 9406]
def part1 : List ℕ := [9407, 9408, 9409, 9410, 9411, 9412, 9413, 9414, 9415, 9416, 9417, 9418, 9419, 9420, 9421, 9422]
def part2 : List ℕ := [9423, 9424, 9425, 9426, 9427, 9428, 9429, 9430, 9431, 9432, 9433, 9434, 9435, 9436, 9437, 9438]
def part3 : List ℕ := [9439, 9440, 9441, 9442, 9443, 9444, 9445, 9446, 9447, 9448, 9449, 9450, 9451, 9452, 9453, 9454]
def part4 : List ℕ := [9455, 9456, 9457, 9458, 9459, 9460, 9461, 9462, 9463, 9464, 9465, 9466, 9467, 9468, 9469, 9470]
def part5 : List ℕ := [9471, 9472, 9473, 9474, 9475, 9476, 9477, 9478, 9479, 9480, 9481, 9482, 9483, 9484, 9485, 9486]
def part6 : List ℕ := [9487, 9488, 9489, 9490, 9491, 9492, 9493, 9494, 9495, 9496, 9497, 9498, 9499, 9500, 9501, 9502]
def part7 : List ℕ := [9503, 9504, 9505, 9506, 9507, 9508, 9509, 9510, 9511, 9512, 9513, 9514, 9515, 9516, 9517, 9518]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 9391 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 9391 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 9391 9519 := isem_of_all desc 15115 9391 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_09391
