import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_13975`: parents 13975 … 14102

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 13975 14103` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_13975
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨19901, by decide⟩),
  (.live ⟨19902, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨19903, by decide⟩, .live ⟨19904, by decide⟩),
  (.live ⟨19905, by decide⟩, .live ⟨19906, by decide⟩),
  (.live ⟨19907, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨19908, by decide⟩),
  (.live ⟨19909, by decide⟩, .live ⟨19910, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨19911, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨19912, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨19913, by decide⟩, .live ⟨19914, by decide⟩),
  (.live ⟨19915, by decide⟩, .live ⟨19916, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨19917, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,true,false,false,false], .live ⟨19918, by decide⟩),
  (.live ⟨19919, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨19920, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨19921, by decide⟩),
  (.live ⟨19922, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨19923, by decide⟩, .live ⟨19924, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false]⟩ [false,true,false,true,true,false,true,true,false,false,true,false], .live ⟨19925, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,true,false,false,false], .live ⟨19926, by decide⟩),
  (.live ⟨19927, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨19928, by decide⟩, .live ⟨19929, by decide⟩),
  (.live ⟨19930, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,true]⟩ [true,false,true,true,true,false,false,true,true,false,true]),
  (.live ⟨19931, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,false,false,true,false], .live ⟨19932, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,true,false,false,false], .live ⟨19933, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨19934, by decide⟩),
  (.live ⟨19935, by decide⟩, .live ⟨19936, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .live ⟨19937, by decide⟩),
  (.live ⟨19938, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨19939, by decide⟩, .live ⟨19940, by decide⟩),
  (.live ⟨19941, by decide⟩, .live ⟨19942, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨19943, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨19944, by decide⟩, .live ⟨19945, by decide⟩),
  (.live ⟨19946, by decide⟩, .live ⟨19947, by decide⟩),
  (.live ⟨19948, by decide⟩, .live ⟨19949, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨19950, by decide⟩, .live ⟨19951, by decide⟩),
  (.live ⟨19952, by decide⟩, .live ⟨19953, by decide⟩),
  (.live ⟨19954, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨19955, by decide⟩),
  (.live ⟨19956, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨19957, by decide⟩, .live ⟨19958, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false]⟩ [false,true,true,false,true,false,true,false,false,true,true,false], .live ⟨19959, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,true,true,false,false,false], .live ⟨19960, by decide⟩),
  (.live ⟨19961, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨19962, by decide⟩, .live ⟨19963, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨19964, by decide⟩),
  (.live ⟨19965, by decide⟩, .live ⟨19966, by decide⟩),
  (.live ⟨19967, by decide⟩, .live ⟨19968, by decide⟩),
  (.live ⟨19969, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨19970, by decide⟩, .live ⟨19971, by decide⟩),
  (.live ⟨19972, by decide⟩, .cut ⟨[true], [false], [true,true,false,false]⟩ [true,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨19973, by decide⟩, .live ⟨19974, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨19975, by decide⟩),
  (.live ⟨19976, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨19977, by decide⟩, .live ⟨19978, by decide⟩),
  (.live ⟨19979, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨19980, by decide⟩),
  (.live ⟨19981, by decide⟩, .live ⟨19982, by decide⟩),
  (.live ⟨19983, by decide⟩, .live ⟨19984, by decide⟩),
  (.live ⟨19985, by decide⟩, .live ⟨19986, by decide⟩),
  (.live ⟨19987, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,true,false,false,false], .live ⟨19988, by decide⟩),
  (.live ⟨19989, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨19990, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,true,true,false,false,false], .live ⟨19991, by decide⟩),
  (.live ⟨19992, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨19993, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,false,false,false], .live ⟨19994, by decide⟩),
  (.live ⟨19995, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨19996, by decide⟩, .live ⟨19997, by decide⟩),
  (.live ⟨19998, by decide⟩, .live ⟨19999, by decide⟩),
  (.live ⟨20000, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨20001, by decide⟩),
  (.live ⟨20002, by decide⟩, .live ⟨20003, by decide⟩),
  (.live ⟨20004, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨20005, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,false,false,false], .live ⟨20006, by decide⟩),
  (.live ⟨20007, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨20008, by decide⟩, .live ⟨20009, by decide⟩),
  (.live ⟨20010, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨20011, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨20012, by decide⟩),
  (.live ⟨20013, by decide⟩, .live ⟨20014, by decide⟩),
  (.live ⟨20015, by decide⟩, .live ⟨20016, by decide⟩),
  (.live ⟨20017, by decide⟩, .live ⟨20018, by decide⟩),
  (.live ⟨20019, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨20020, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .live ⟨20021, by decide⟩),
  (.live ⟨20022, by decide⟩, .live ⟨20023, by decide⟩),
  (.live ⟨20024, by decide⟩, .live ⟨20025, by decide⟩),
  (.live ⟨20026, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,false,false], .live ⟨20027, by decide⟩),
  (.live ⟨20028, by decide⟩, .live ⟨20029, by decide⟩),
  (.live ⟨20030, by decide⟩, .live ⟨20031, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨20032, by decide⟩),
  (.live ⟨20033, by decide⟩, .live ⟨20034, by decide⟩),
  (.live ⟨20035, by decide⟩, .live ⟨20036, by decide⟩),
  (.live ⟨20037, by decide⟩, .live ⟨20038, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,false], .live ⟨20039, by decide⟩),
  (.live ⟨20040, by decide⟩, .live ⟨20041, by decide⟩),
  (.live ⟨20042, by decide⟩, .live ⟨20043, by decide⟩),
  (.live ⟨20044, by decide⟩, .live ⟨20045, by decide⟩),
  (.live ⟨20046, by decide⟩, .live ⟨20047, by decide⟩),
  (.live ⟨20048, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,false], .live ⟨20049, by decide⟩),
  (.live ⟨20050, by decide⟩, .live ⟨20051, by decide⟩),
  (.live ⟨20052, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨20053, by decide⟩),
  (.live ⟨20054, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨20055, by decide⟩, .live ⟨20056, by decide⟩),
  (.live ⟨20057, by decide⟩, .live ⟨20058, by decide⟩),
  (.live ⟨20059, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,false], .live ⟨20060, by decide⟩),
  (.live ⟨20061, by decide⟩, .live ⟨20062, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 13975) (.missing, .missing)
def part0 : List ℕ := [13975, 13976, 13977, 13978, 13979, 13980, 13981, 13982, 13983, 13984, 13985, 13986, 13987, 13988, 13989, 13990]
def part1 : List ℕ := [13991, 13992, 13993, 13994, 13995, 13996, 13997, 13998, 13999, 14000, 14001, 14002, 14003, 14004, 14005, 14006]
def part2 : List ℕ := [14007, 14008, 14009, 14010, 14011, 14012, 14013, 14014, 14015, 14016, 14017, 14018, 14019, 14020, 14021, 14022]
def part3 : List ℕ := [14023, 14024, 14025, 14026, 14027, 14028, 14029, 14030, 14031, 14032, 14033, 14034, 14035, 14036, 14037, 14038]
def part4 : List ℕ := [14039, 14040, 14041, 14042, 14043, 14044, 14045, 14046, 14047, 14048, 14049, 14050, 14051, 14052, 14053, 14054]
def part5 : List ℕ := [14055, 14056, 14057, 14058, 14059, 14060, 14061, 14062, 14063, 14064, 14065, 14066, 14067, 14068, 14069, 14070]
def part6 : List ℕ := [14071, 14072, 14073, 14074, 14075, 14076, 14077, 14078, 14079, 14080, 14081, 14082, 14083, 14084, 14085, 14086]
def part7 : List ℕ := [14087, 14088, 14089, 14090, 14091, 14092, 14093, 14094, 14095, 14096, 14097, 14098, 14099, 14100, 14101, 14102]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 13975 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 13975 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 13975 14103 := isem_of_all desc 21353 13975 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_13975
