import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_13207`: parents 13207 … 13334

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 13207 13335` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_13207
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨18902, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨18903, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,false,false,false,true]⟩ [true,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨18904, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,true,false], .live ⟨18905, by decide⟩),
  (.live ⟨18906, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨18907, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨18908, by decide⟩, .live ⟨18909, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,true,false], .live ⟨18910, by decide⟩),
  (.live ⟨18911, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨18912, by decide⟩, .live ⟨18913, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,true,false], .live ⟨18914, by decide⟩),
  (.live ⟨18915, by decide⟩, .live ⟨18916, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true]⟩ [false,true,true,false,false,false,false,false,false,true,false,true,true,false], .live ⟨18917, by decide⟩),
  (.live ⟨18918, by decide⟩, .live ⟨18919, by decide⟩),
  (.live ⟨18920, by decide⟩, .live ⟨18921, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨18922, by decide⟩),
  (.live ⟨18923, by decide⟩, .live ⟨18924, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨18925, by decide⟩, .live ⟨18926, by decide⟩),
  (.live ⟨18927, by decide⟩, .live ⟨18928, by decide⟩),
  (.live ⟨18929, by decide⟩, .live ⟨18930, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,false,true,true,false], .live ⟨18931, by decide⟩),
  (.live ⟨18932, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨18933, by decide⟩, .live ⟨18934, by decide⟩),
  (.live ⟨18935, by decide⟩, .live ⟨18936, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨18937, by decide⟩, .live ⟨18938, by decide⟩),
  (.live ⟨18939, by decide⟩, .live ⟨18940, by decide⟩),
  (.live ⟨18941, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨18942, by decide⟩, .live ⟨18943, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨18944, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨18945, by decide⟩, .live ⟨18946, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨18947, by decide⟩, .live ⟨18948, by decide⟩),
  (.live ⟨18949, by decide⟩, .live ⟨18950, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨18951, by decide⟩, .live ⟨18952, by decide⟩),
  (.live ⟨18953, by decide⟩, .live ⟨18954, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨18955, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,true,true,false], .live ⟨18956, by decide⟩),
  (.live ⟨18957, by decide⟩, .live ⟨18958, by decide⟩),
  (.live ⟨18959, by decide⟩, .live ⟨18960, by decide⟩),
  (.live ⟨18961, by decide⟩, .live ⟨18962, by decide⟩),
  (.live ⟨18963, by decide⟩, .live ⟨18964, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨18965, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,true,true,false], .live ⟨18966, by decide⟩),
  (.live ⟨18967, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨18968, by decide⟩, .live ⟨18969, by decide⟩),
  (.live ⟨18970, by decide⟩, .live ⟨18971, by decide⟩),
  (.live ⟨18972, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨18973, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨18974, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨18975, by decide⟩),
  (.live ⟨18976, by decide⟩, .live ⟨18977, by decide⟩),
  (.live ⟨18978, by decide⟩, .live ⟨18979, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨18980, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨18981, by decide⟩, .live ⟨18982, by decide⟩),
  (.live ⟨18983, by decide⟩, .live ⟨18984, by decide⟩),
  (.live ⟨18985, by decide⟩, .live ⟨18986, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨18987, by decide⟩),
  (.live ⟨18988, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨18989, by decide⟩, .live ⟨18990, by decide⟩),
  (.live ⟨18991, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨18992, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨18993, by decide⟩, .live ⟨18994, by decide⟩),
  (.live ⟨18995, by decide⟩, .live ⟨18996, by decide⟩),
  (.live ⟨18997, by decide⟩, .live ⟨18998, by decide⟩),
  (.live ⟨18999, by decide⟩, .live ⟨19000, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨19001, by decide⟩, .live ⟨19002, by decide⟩),
  (.live ⟨19003, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨19004, by decide⟩, .live ⟨19005, by decide⟩),
  (.live ⟨19006, by decide⟩, .live ⟨19007, by decide⟩),
  (.live ⟨19008, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨19009, by decide⟩, .live ⟨19010, by decide⟩),
  (.live ⟨19011, by decide⟩, .live ⟨19012, by decide⟩),
  (.live ⟨19013, by decide⟩, .live ⟨19014, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨19015, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨19016, by decide⟩, .live ⟨19017, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,false,true,true,false], .live ⟨19018, by decide⟩),
  (.live ⟨19019, by decide⟩, .live ⟨19020, by decide⟩),
  (.live ⟨19021, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,false,true]),
  (.live ⟨19022, by decide⟩, .live ⟨19023, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨19024, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,false,true]),
  (.live ⟨19025, by decide⟩, .live ⟨19026, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨19027, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨19028, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,false,true,true,false], .live ⟨19029, by decide⟩),
  (.live ⟨19030, by decide⟩, .live ⟨19031, by decide⟩),
  (.live ⟨19032, by decide⟩, .live ⟨19033, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨19034, by decide⟩),
  (.live ⟨19035, by decide⟩, .live ⟨19036, by decide⟩),
  (.live ⟨19037, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨19038, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨19039, by decide⟩, .live ⟨19040, by decide⟩),
  (.live ⟨19041, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨19042, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨19043, by decide⟩, .live ⟨19044, by decide⟩),
  (.live ⟨19045, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨19046, by decide⟩, .live ⟨19047, by decide⟩),
  (.live ⟨19048, by decide⟩, .live ⟨19049, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨19050, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .live ⟨19051, by decide⟩),
  (.live ⟨19052, by decide⟩, .live ⟨19053, by decide⟩),
  (.live ⟨19054, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨19055, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨19056, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨19057, by decide⟩),
  (.live ⟨19058, by decide⟩, .live ⟨19059, by decide⟩),
  (.live ⟨19060, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨19061, by decide⟩, .live ⟨19062, by decide⟩),
  (.live ⟨19063, by decide⟩, .live ⟨19064, by decide⟩),
  (.live ⟨19065, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨19066, by decide⟩, .live ⟨19067, by decide⟩),
  (.live ⟨19068, by decide⟩, .live ⟨19069, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 13207) (.missing, .missing)
def part0 : List ℕ := [13207, 13208, 13209, 13210, 13211, 13212, 13213, 13214, 13215, 13216, 13217, 13218, 13219, 13220, 13221, 13222]
def part1 : List ℕ := [13223, 13224, 13225, 13226, 13227, 13228, 13229, 13230, 13231, 13232, 13233, 13234, 13235, 13236, 13237, 13238]
def part2 : List ℕ := [13239, 13240, 13241, 13242, 13243, 13244, 13245, 13246, 13247, 13248, 13249, 13250, 13251, 13252, 13253, 13254]
def part3 : List ℕ := [13255, 13256, 13257, 13258, 13259, 13260, 13261, 13262, 13263, 13264, 13265, 13266, 13267, 13268, 13269, 13270]
def part4 : List ℕ := [13271, 13272, 13273, 13274, 13275, 13276, 13277, 13278, 13279, 13280, 13281, 13282, 13283, 13284, 13285, 13286]
def part5 : List ℕ := [13287, 13288, 13289, 13290, 13291, 13292, 13293, 13294, 13295, 13296, 13297, 13298, 13299, 13300, 13301, 13302]
def part6 : List ℕ := [13303, 13304, 13305, 13306, 13307, 13308, 13309, 13310, 13311, 13312, 13313, 13314, 13315, 13316, 13317, 13318]
def part7 : List ℕ := [13319, 13320, 13321, 13322, 13323, 13324, 13325, 13326, 13327, 13328, 13329, 13330, 13331, 13332, 13333, 13334]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 13207 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 13207 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 13207 13335 := isem_of_all desc 21353 13207 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_13207
