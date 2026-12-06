import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_35169`: parents 35169 … 35296

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 35169 35297` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_35169
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨43935, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,true,true,true,false,true]),
  (.live ⟨43936, by decide⟩, .live ⟨43937, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨43938, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,true,false]⟩ [false,true,false,true,true,false,true,true,true,false,false,true,false], .live ⟨43939, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,true,true,false,false,false], .live ⟨43940, by decide⟩),
  (.live ⟨43941, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨43942, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true,true,false,false,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,true,true,false,false,false], .live ⟨43943, by decide⟩),
  (.live ⟨43944, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨43945, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,true,false], .live ⟨43946, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true]⟩ [false,true,true,false,false,true,false,false,true,false,true,true,false], .live ⟨43947, by decide⟩),
  (.live ⟨43948, by decide⟩, .live ⟨43949, by decide⟩),
  (.live ⟨43950, by decide⟩, .live ⟨43951, by decide⟩),
  (.live ⟨43952, by decide⟩, .live ⟨43953, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨43954, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨43955, by decide⟩, .live ⟨43956, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨43957, by decide⟩, .live ⟨43958, by decide⟩),
  (.live ⟨43959, by decide⟩, .live ⟨43960, by decide⟩),
  (.live ⟨43961, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨43962, by decide⟩),
  (.live ⟨43963, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨43964, by decide⟩, .live ⟨43965, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,false,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false]⟩ [true,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨43966, by decide⟩, .live ⟨43967, by decide⟩),
  (.live ⟨43968, by decide⟩, .live ⟨43969, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨43970, by decide⟩, .live ⟨43971, by decide⟩),
  (.live ⟨43972, by decide⟩, .live ⟨43973, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .live ⟨43974, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨43975, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,true]⟩ [true,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨43976, by decide⟩, .live ⟨43977, by decide⟩),
  (.live ⟨43978, by decide⟩, .live ⟨43979, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨43980, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,false,true,true,true,true,false,false,false], .live ⟨43981, by decide⟩),
  (.live ⟨43982, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨43983, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨43984, by decide⟩, .live ⟨43985, by decide⟩),
  (.live ⟨43986, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true]⟩ [true,false,true,true,false,false,true,true,true,false,true]),
  (.live ⟨43987, by decide⟩, .live ⟨43988, by decide⟩),
  (.live ⟨43989, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨43990, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,false,false,false], .live ⟨43991, by decide⟩),
  (.live ⟨43992, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨43993, by decide⟩, .live ⟨43994, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,true,false,false,false], .live ⟨43995, by decide⟩),
  (.live ⟨43996, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨43997, by decide⟩, .live ⟨43998, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,true,false,false,false], .live ⟨43999, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨44000, by decide⟩),
  (.live ⟨44001, by decide⟩, .live ⟨44002, by decide⟩),
  (.live ⟨44003, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨44004, by decide⟩),
  (.live ⟨44005, by decide⟩, .live ⟨44006, by decide⟩),
  (.live ⟨44007, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨44008, by decide⟩, .live ⟨44009, by decide⟩),
  (.live ⟨44010, by decide⟩, .live ⟨44011, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨44012, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,true,false,false,true,true,false,false,false], .live ⟨44013, by decide⟩),
  (.live ⟨44014, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨44015, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,true,false,false,false], .live ⟨44016, by decide⟩),
  (.live ⟨44017, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨44018, by decide⟩, .live ⟨44019, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,true,true,false,false,false], .live ⟨44020, by decide⟩),
  (.live ⟨44021, by decide⟩, .live ⟨44022, by decide⟩),
  (.live ⟨44023, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨44024, by decide⟩),
  (.live ⟨44025, by decide⟩, .live ⟨44026, by decide⟩),
  (.live ⟨44027, by decide⟩, .live ⟨44028, by decide⟩),
  (.live ⟨44029, by decide⟩, .live ⟨44030, by decide⟩),
  (.live ⟨44031, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,true,false,false,false], .live ⟨44032, by decide⟩),
  (.live ⟨44033, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨44034, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,false,true,true,false,false,false], .live ⟨44035, by decide⟩),
  (.live ⟨44036, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨44037, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,true,false,false,false], .live ⟨44038, by decide⟩),
  (.live ⟨44039, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨44040, by decide⟩, .live ⟨44041, by decide⟩),
  (.live ⟨44042, by decide⟩, .live ⟨44043, by decide⟩),
  (.live ⟨44044, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,false], .live ⟨44045, by decide⟩),
  (.live ⟨44046, by decide⟩, .live ⟨44047, by decide⟩),
  (.live ⟨44048, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨44049, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,false,false,false], .live ⟨44050, by decide⟩),
  (.live ⟨44051, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨44052, by decide⟩, .live ⟨44053, by decide⟩),
  (.live ⟨44054, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨44055, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,false,false], .live ⟨44056, by decide⟩),
  (.live ⟨44057, by decide⟩, .live ⟨44058, by decide⟩),
  (.live ⟨44059, by decide⟩, .live ⟨44060, by decide⟩),
  (.live ⟨44061, by decide⟩, .live ⟨44062, by decide⟩),
  (.live ⟨44063, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨44064, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,true,false,false,false], .live ⟨44065, by decide⟩),
  (.live ⟨44066, by decide⟩, .live ⟨44067, by decide⟩),
  (.live ⟨44068, by decide⟩, .live ⟨44069, by decide⟩),
  (.live ⟨44070, by decide⟩, .live ⟨44071, by decide⟩),
  (.live ⟨44072, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨44073, by decide⟩),
  (.live ⟨44074, by decide⟩, .live ⟨44075, by decide⟩),
  (.live ⟨44076, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨44077, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨44078, by decide⟩, .live ⟨44079, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true,true,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨44080, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨44081, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,false,true,true,true]⟩ [false,true,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨44082, by decide⟩),
  (.live ⟨44083, by decide⟩, .live ⟨44084, by decide⟩),
  (.live ⟨44085, by decide⟩, .live ⟨44086, by decide⟩),
  (.live ⟨44087, by decide⟩, .live ⟨44088, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 35169) (.missing, .missing)
def part0 : List ℕ := [35169, 35170, 35171, 35172, 35173, 35174, 35175, 35176, 35177, 35178, 35179, 35180, 35181, 35182, 35183, 35184]
def part1 : List ℕ := [35185, 35186, 35187, 35188, 35189, 35190, 35191, 35192, 35193, 35194, 35195, 35196, 35197, 35198, 35199, 35200]
def part2 : List ℕ := [35201, 35202, 35203, 35204, 35205, 35206, 35207, 35208, 35209, 35210, 35211, 35212, 35213, 35214, 35215, 35216]
def part3 : List ℕ := [35217, 35218, 35219, 35220, 35221, 35222, 35223, 35224, 35225, 35226, 35227, 35228, 35229, 35230, 35231, 35232]
def part4 : List ℕ := [35233, 35234, 35235, 35236, 35237, 35238, 35239, 35240, 35241, 35242, 35243, 35244, 35245, 35246, 35247, 35248]
def part5 : List ℕ := [35249, 35250, 35251, 35252, 35253, 35254, 35255, 35256, 35257, 35258, 35259, 35260, 35261, 35262, 35263, 35264]
def part6 : List ℕ := [35265, 35266, 35267, 35268, 35269, 35270, 35271, 35272, 35273, 35274, 35275, 35276, 35277, 35278, 35279, 35280]
def part7 : List ℕ := [35281, 35282, 35283, 35284, 35285, 35286, 35287, 35288, 35289, 35290, 35291, 35292, 35293, 35294, 35295, 35296]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 35169 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 46291) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 46291) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 35169 128).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 46291) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 46291) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 46291) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 35169 35297 := isem_of_all desc 46291 35169 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_35169
