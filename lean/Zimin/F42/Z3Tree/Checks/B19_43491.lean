import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B19_43491`: parents 43491 … 43618

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 54811
(`brOkD desc 54811`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 54811 43491 43619` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B19_43491
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨52079, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,false,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨52080, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨52081, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨52082, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,true,true,true,true,true,true,false]⟩ [false,true,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨52083, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨52084, by decide⟩, .live ⟨52085, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨52086, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨52087, by decide⟩, .live ⟨52088, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨52089, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨52090, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨52091, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,true,true,true,true,true]⟩ [true,false,true,false,false,true,false,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨52092, by decide⟩, .live ⟨52093, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨52094, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨52095, by decide⟩, .live ⟨52096, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨52097, by decide⟩),
  (.live ⟨52098, by decide⟩, .live ⟨52099, by decide⟩),
  (.live ⟨52100, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨52101, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,false,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨52102, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨52103, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨52104, by decide⟩, .live ⟨52105, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨52106, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,true,true,true,true,true,false,false]⟩ [false,true,true,false,true,false,false,true,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨52107, by decide⟩),
  (.live ⟨52108, by decide⟩, .live ⟨52109, by decide⟩),
  (.live ⟨52110, by decide⟩, .live ⟨52111, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨52112, by decide⟩),
  (.live ⟨52113, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨52114, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨52115, by decide⟩),
  (.live ⟨52116, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,false,false,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨52117, by decide⟩, .live ⟨52118, by decide⟩),
  (.live ⟨52119, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨52120, by decide⟩, .live ⟨52121, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨52122, by decide⟩),
  (.live ⟨52123, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨52124, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨52125, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false,true,true,true]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,true,true,true,false,true]),
  (.live ⟨52126, by decide⟩, .live ⟨52127, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨52128, by decide⟩),
  (.live ⟨52129, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨52130, by decide⟩, .live ⟨52131, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨52132, by decide⟩),
  (.live ⟨52133, by decide⟩, .live ⟨52134, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.live ⟨52135, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,false,true,false,false,true,true,true,true,true,false,true]),
  (.live ⟨52136, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨52137, by decide⟩, .live ⟨52138, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨52139, by decide⟩),
  (.live ⟨52140, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true,true,true,true,false,false]⟩ [true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨52141, by decide⟩, .live ⟨52142, by decide⟩),
  (.live ⟨52143, by decide⟩, .live ⟨52144, by decide⟩),
  (.live ⟨52145, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,false,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨52146, by decide⟩, .live ⟨52147, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨52148, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,false,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨52149, by decide⟩, .live ⟨52150, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨52151, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,false,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨52152, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨52153, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨52154, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,false,true,true,false], .live ⟨52155, by decide⟩),
  (.live ⟨52156, by decide⟩, .live ⟨52157, by decide⟩),
  (.live ⟨52158, by decide⟩, .live ⟨52159, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨52160, by decide⟩),
  (.live ⟨52161, by decide⟩, .live ⟨52162, by decide⟩),
  (.live ⟨52163, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨52164, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false,true,true,true,true,true]⟩ [true,false,true,true,false,false,true,false,false,true,true,true,true,true,true,false,true]),
  (.live ⟨52165, by decide⟩, .live ⟨52166, by decide⟩),
  (.live ⟨52167, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,false,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨52168, by decide⟩),
  (.live ⟨52169, by decide⟩, .live ⟨52170, by decide⟩),
  (.live ⟨52171, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,false,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨52172, by decide⟩, .live ⟨52173, by decide⟩),
  (.live ⟨52174, by decide⟩, .live ⟨52175, by decide⟩),
  (.live ⟨52176, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,true,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨52177, by decide⟩, .live ⟨52178, by decide⟩),
  (.live ⟨52179, by decide⟩, .live ⟨52180, by decide⟩),
  (.live ⟨52181, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨52182, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨52183, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨52184, by decide⟩, .live ⟨52185, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨52186, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false,false,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨52187, by decide⟩, .live ⟨52188, by decide⟩),
  (.live ⟨52189, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨52190, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨52191, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨52192, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false,true,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨52193, by decide⟩, .live ⟨52194, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨52195, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨52196, by decide⟩),
  (.live ⟨52197, by decide⟩, .live ⟨52198, by decide⟩),
  (.live ⟨52199, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨52200, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨52201, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨52202, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false,false,true,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨52203, by decide⟩, .live ⟨52204, by decide⟩),
  (.live ⟨52205, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,false,false,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨52206, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 43491) (.missing, .missing)
def part0 : List ℕ := [43491, 43492, 43493, 43494, 43495, 43496, 43497, 43498, 43499, 43500, 43501, 43502, 43503, 43504, 43505, 43506]
def part1 : List ℕ := [43507, 43508, 43509, 43510, 43511, 43512, 43513, 43514, 43515, 43516, 43517, 43518, 43519, 43520, 43521, 43522]
def part2 : List ℕ := [43523, 43524, 43525, 43526, 43527, 43528, 43529, 43530, 43531, 43532, 43533, 43534, 43535, 43536, 43537, 43538]
def part3 : List ℕ := [43539, 43540, 43541, 43542, 43543, 43544, 43545, 43546, 43547, 43548, 43549, 43550, 43551, 43552, 43553, 43554]
def part4 : List ℕ := [43555, 43556, 43557, 43558, 43559, 43560, 43561, 43562, 43563, 43564, 43565, 43566, 43567, 43568, 43569, 43570]
def part5 : List ℕ := [43571, 43572, 43573, 43574, 43575, 43576, 43577, 43578, 43579, 43580, 43581, 43582, 43583, 43584, 43585, 43586]
def part6 : List ℕ := [43587, 43588, 43589, 43590, 43591, 43592, 43593, 43594, 43595, 43596, 43597, 43598, 43599, 43600, 43601, 43602]
def part7 : List ℕ := [43603, 43604, 43605, 43606, 43607, 43608, 43609, 43610, 43611, 43612, 43613, 43614, 43615, 43616, 43617, 43618]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 43491 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 54811) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 54811) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 54811) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 54811) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 54811) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 54811) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 54811) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 54811) = true := by decide +kernel
theorem chunk_checked : (List.range' 43491 128).all (brOkD desc 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 54811) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 54811) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 54811) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 54811) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 54811) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 54811) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 54811) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 54811 43491 43619 := isem_of_all desc 54811 43491 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B19_43491
