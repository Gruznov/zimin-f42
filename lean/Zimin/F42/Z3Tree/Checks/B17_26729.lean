import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_26729`: parents 26729 … 26856

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 26729 26857` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_26729
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨34933, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨34934, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨34935, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨34936, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨34937, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨34938, by decide⟩),
  (.live ⟨34939, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨34940, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨34941, by decide⟩),
  (.live ⟨34942, by decide⟩, .live ⟨34943, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨34944, by decide⟩),
  (.live ⟨34945, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨34946, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨34947, by decide⟩, .live ⟨34948, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨34949, by decide⟩),
  (.live ⟨34950, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨34951, by decide⟩, .live ⟨34952, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨34953, by decide⟩),
  (.live ⟨34954, by decide⟩, .live ⟨34955, by decide⟩),
  (.live ⟨34956, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,true,false,false,false,false,false]⟩ [true,false,true,true,true,true,false,false,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨34957, by decide⟩, .live ⟨34958, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨34959, by decide⟩),
  (.live ⟨34960, by decide⟩, .live ⟨34961, by decide⟩),
  (.live ⟨34962, by decide⟩, .live ⟨34963, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨34964, by decide⟩),
  (.live ⟨34965, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨34966, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨34967, by decide⟩, .live ⟨34968, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨34969, by decide⟩),
  (.live ⟨34970, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨34971, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨34972, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨34973, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨34974, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨34975, by decide⟩),
  (.live ⟨34976, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨34977, by decide⟩),
  (.live ⟨34978, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨34979, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨34980, by decide⟩, .live ⟨34981, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨34982, by decide⟩),
  (.live ⟨34983, by decide⟩, .live ⟨34984, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34985, by decide⟩),
  (.live ⟨34986, by decide⟩, .live ⟨34987, by decide⟩),
  (.live ⟨34988, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false]⟩ [true,false,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨34989, by decide⟩, .live ⟨34990, by decide⟩),
  (.live ⟨34991, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨34992, by decide⟩),
  (.live ⟨34993, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false,true]),
  (.live ⟨34994, by decide⟩, .live ⟨34995, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨34996, by decide⟩),
  (.live ⟨34997, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.live ⟨34998, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.live ⟨34999, by decide⟩, .live ⟨35000, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨35001, by decide⟩),
  (.live ⟨35002, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,false,true,true,false,true]),
  (.live ⟨35003, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,false,true]),
  (.live ⟨35004, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨35005, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨35006, by decide⟩),
  (.live ⟨35007, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨35008, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,true]),
  (.live ⟨35009, by decide⟩, .live ⟨35010, by decide⟩),
  (.live ⟨35011, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨35012, by decide⟩, .live ⟨35013, by decide⟩),
  (.live ⟨35014, by decide⟩, .live ⟨35015, by decide⟩),
  (.live ⟨35016, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨35017, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨35018, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,true]),
  (.live ⟨35019, by decide⟩, .live ⟨35020, by decide⟩),
  (.live ⟨35021, by decide⟩, .live ⟨35022, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨35023, by decide⟩),
  (.live ⟨35024, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨35025, by decide⟩, .live ⟨35026, by decide⟩),
  (.live ⟨35027, by decide⟩, .live ⟨35028, by decide⟩),
  (.live ⟨35029, by decide⟩, .live ⟨35030, by decide⟩),
  (.live ⟨35031, by decide⟩, .live ⟨35032, by decide⟩),
  (.live ⟨35033, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨35034, by decide⟩),
  (.live ⟨35035, by decide⟩, .live ⟨35036, by decide⟩),
  (.live ⟨35037, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨35038, by decide⟩),
  (.live ⟨35039, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨35040, by decide⟩, .live ⟨35041, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨35042, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .live ⟨35043, by decide⟩),
  (.live ⟨35044, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨35045, by decide⟩, .live ⟨35046, by decide⟩),
  (.live ⟨35047, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨35048, by decide⟩, .live ⟨35049, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨35050, by decide⟩),
  (.live ⟨35051, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨35052, by decide⟩, .live ⟨35053, by decide⟩),
  (.live ⟨35054, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨35055, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .live ⟨35056, by decide⟩),
  (.live ⟨35057, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨35058, by decide⟩, .live ⟨35059, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨35060, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨35061, by decide⟩),
  (.live ⟨35062, by decide⟩, .live ⟨35063, by decide⟩),
  (.live ⟨35064, by decide⟩, .live ⟨35065, by decide⟩),
  (.live ⟨35066, by decide⟩, .live ⟨35067, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨35068, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨35069, by decide⟩, .live ⟨35070, by decide⟩),
  (.live ⟨35071, by decide⟩, .live ⟨35072, by decide⟩),
  (.live ⟨35073, by decide⟩, .live ⟨35074, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨35075, by decide⟩),
  (.live ⟨35076, by decide⟩, .live ⟨35077, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨35078, by decide⟩),
  (.live ⟨35079, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨35080, by decide⟩, .live ⟨35081, by decide⟩),
  (.live ⟨35082, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨35083, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨35084, by decide⟩),
  (.live ⟨35085, by decide⟩, .live ⟨35086, by decide⟩),
  (.live ⟨35087, by decide⟩, .live ⟨35088, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 26729) (.missing, .missing)
def part0 : List ℕ := [26729, 26730, 26731, 26732, 26733, 26734, 26735, 26736, 26737, 26738, 26739, 26740, 26741, 26742, 26743, 26744]
def part1 : List ℕ := [26745, 26746, 26747, 26748, 26749, 26750, 26751, 26752, 26753, 26754, 26755, 26756, 26757, 26758, 26759, 26760]
def part2 : List ℕ := [26761, 26762, 26763, 26764, 26765, 26766, 26767, 26768, 26769, 26770, 26771, 26772, 26773, 26774, 26775, 26776]
def part3 : List ℕ := [26777, 26778, 26779, 26780, 26781, 26782, 26783, 26784, 26785, 26786, 26787, 26788, 26789, 26790, 26791, 26792]
def part4 : List ℕ := [26793, 26794, 26795, 26796, 26797, 26798, 26799, 26800, 26801, 26802, 26803, 26804, 26805, 26806, 26807, 26808]
def part5 : List ℕ := [26809, 26810, 26811, 26812, 26813, 26814, 26815, 26816, 26817, 26818, 26819, 26820, 26821, 26822, 26823, 26824]
def part6 : List ℕ := [26825, 26826, 26827, 26828, 26829, 26830, 26831, 26832, 26833, 26834, 26835, 26836, 26837, 26838, 26839, 26840]
def part7 : List ℕ := [26841, 26842, 26843, 26844, 26845, 26846, 26847, 26848, 26849, 26850, 26851, 26852, 26853, 26854, 26855, 26856]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 26729 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 26729 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 26729 26857 := isem_of_all desc 37411 26729 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_26729
