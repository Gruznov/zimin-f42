import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_07215`: parents 7215 … 7342

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 7215 7343` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_07215
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨10937, by decide⟩, .live ⟨10938, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨10939, by decide⟩),
  (.live ⟨10940, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨10941, by decide⟩, .live ⟨10942, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,false], .live ⟨10943, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨10944, by decide⟩),
  (.live ⟨10945, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨10946, by decide⟩, .live ⟨10947, by decide⟩),
  (.live ⟨10948, by decide⟩, .live ⟨10949, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,false], .live ⟨10950, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨10951, by decide⟩),
  (.live ⟨10952, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨10953, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨10954, by decide⟩, .live ⟨10955, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨10956, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨10957, by decide⟩),
  (.live ⟨10958, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨10959, by decide⟩, .live ⟨10960, by decide⟩),
  (.live ⟨10961, by decide⟩, .live ⟨10962, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨10963, by decide⟩),
  (.live ⟨10964, by decide⟩, .live ⟨10965, by decide⟩),
  (.live ⟨10966, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨10967, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨10968, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨10969, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨10970, by decide⟩),
  (.live ⟨10971, by decide⟩, .live ⟨10972, by decide⟩),
  (.live ⟨10973, by decide⟩, .live ⟨10974, by decide⟩),
  (.live ⟨10975, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨10976, by decide⟩, .live ⟨10977, by decide⟩),
  (.live ⟨10978, by decide⟩, .live ⟨10979, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨10980, by decide⟩),
  (.live ⟨10981, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨10982, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨10983, by decide⟩, .live ⟨10984, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨10985, by decide⟩),
  (.live ⟨10986, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨10987, by decide⟩, .live ⟨10988, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨10989, by decide⟩),
  (.live ⟨10990, by decide⟩, .live ⟨10991, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨10992, by decide⟩),
  (.live ⟨10993, by decide⟩, .live ⟨10994, by decide⟩),
  (.live ⟨10995, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨10996, by decide⟩, .live ⟨10997, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨10998, by decide⟩),
  (.live ⟨10999, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨11000, by decide⟩, .live ⟨11001, by decide⟩),
  (.live ⟨11002, by decide⟩, .live ⟨11003, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,false,true,false], .live ⟨11004, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨11005, by decide⟩),
  (.live ⟨11006, by decide⟩, .live ⟨11007, by decide⟩),
  (.live ⟨11008, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨11009, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨11010, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨11011, by decide⟩, .live ⟨11012, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,false,true,false], .live ⟨11013, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨11014, by decide⟩),
  (.live ⟨11015, by decide⟩, .live ⟨11016, by decide⟩),
  (.live ⟨11017, by decide⟩, .live ⟨11018, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,false,true,false], .live ⟨11019, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨11020, by decide⟩, .live ⟨11021, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨11022, by decide⟩),
  (.live ⟨11023, by decide⟩, .live ⟨11024, by decide⟩),
  (.live ⟨11025, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,false,true,false], .live ⟨11026, by decide⟩),
  (.live ⟨11027, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨11028, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨11029, by decide⟩),
  (.live ⟨11030, by decide⟩, .live ⟨11031, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨11032, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨11033, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨11034, by decide⟩),
  (.live ⟨11035, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨11036, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨11037, by decide⟩, .live ⟨11038, by decide⟩),
  (.live ⟨11039, by decide⟩, .live ⟨11040, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨11041, by decide⟩),
  (.live ⟨11042, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨11043, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨11044, by decide⟩, .live ⟨11045, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨11046, by decide⟩),
  (.live ⟨11047, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨11048, by decide⟩, .live ⟨11049, by decide⟩),
  (.live ⟨11050, by decide⟩, .live ⟨11051, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,true,false], .live ⟨11052, by decide⟩),
  (.live ⟨11053, by decide⟩, .live ⟨11054, by decide⟩),
  (.live ⟨11055, by decide⟩, .live ⟨11056, by decide⟩),
  (.live ⟨11057, by decide⟩, .live ⟨11058, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,true,false,false,true,true,false], .live ⟨11059, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨11060, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨11061, by decide⟩),
  (.live ⟨11062, by decide⟩, .live ⟨11063, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨11064, by decide⟩),
  (.live ⟨11065, by decide⟩, .live ⟨11066, by decide⟩),
  (.live ⟨11067, by decide⟩, .live ⟨11068, by decide⟩),
  (.live ⟨11069, by decide⟩, .live ⟨11070, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨11071, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨11072, by decide⟩),
  (.live ⟨11073, by decide⟩, .live ⟨11074, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨11075, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,false,true,true,false], .live ⟨11076, by decide⟩),
  (.live ⟨11077, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨11078, by decide⟩, .live ⟨11079, by decide⟩),
  (.live ⟨11080, by decide⟩, .live ⟨11081, by decide⟩),
  (.live ⟨11082, by decide⟩, .live ⟨11083, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨11084, by decide⟩),
  (.live ⟨11085, by decide⟩, .live ⟨11086, by decide⟩),
  (.live ⟨11087, by decide⟩, .live ⟨11088, by decide⟩),
  (.live ⟨11089, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨11090, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true]⟩ [false,true,true,false,false,false,true,false,false,true,false,true,true,false], .live ⟨11091, by decide⟩),
  (.live ⟨11092, by decide⟩, .live ⟨11093, by decide⟩),
  (.live ⟨11094, by decide⟩, .live ⟨11095, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true,false]⟩ [false,true,true,false,false,false,true,false,true,false,false,true,true,false], .live ⟨11096, by decide⟩),
  (.live ⟨11097, by decide⟩, .live ⟨11098, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨11099, by decide⟩),
  (.live ⟨11100, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨11101, by decide⟩, .live ⟨11102, by decide⟩),
  (.live ⟨11103, by decide⟩, .live ⟨11104, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨11105, by decide⟩),
  (.live ⟨11106, by decide⟩, .live ⟨11107, by decide⟩),
  (.live ⟨11108, by decide⟩, .live ⟨11109, by decide⟩),
  (.live ⟨11110, by decide⟩, .live ⟨11111, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨11112, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 7215 < data.size then data[k - 7215]'h else (.missing, .missing)
def part0 : List ℕ := [7215, 7216, 7217, 7218, 7219, 7220, 7221, 7222, 7223, 7224, 7225, 7226, 7227, 7228, 7229, 7230]
def part1 : List ℕ := [7231, 7232, 7233, 7234, 7235, 7236, 7237, 7238, 7239, 7240, 7241, 7242, 7243, 7244, 7245, 7246]
def part2 : List ℕ := [7247, 7248, 7249, 7250, 7251, 7252, 7253, 7254, 7255, 7256, 7257, 7258, 7259, 7260, 7261, 7262]
def part3 : List ℕ := [7263, 7264, 7265, 7266, 7267, 7268, 7269, 7270, 7271, 7272, 7273, 7274, 7275, 7276, 7277, 7278]
def part4 : List ℕ := [7279, 7280, 7281, 7282, 7283, 7284, 7285, 7286, 7287, 7288, 7289, 7290, 7291, 7292, 7293, 7294]
def part5 : List ℕ := [7295, 7296, 7297, 7298, 7299, 7300, 7301, 7302, 7303, 7304, 7305, 7306, 7307, 7308, 7309, 7310]
def part6 : List ℕ := [7311, 7312, 7313, 7314, 7315, 7316, 7317, 7318, 7319, 7320, 7321, 7322, 7323, 7324, 7325, 7326]
def part7 : List ℕ := [7327, 7328, 7329, 7330, 7331, 7332, 7333, 7334, 7335, 7336, 7337, 7338, 7339, 7340, 7341, 7342]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 7215 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 7215 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 7215 7343 := isem_of_all desc 15115 7215 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_07215
