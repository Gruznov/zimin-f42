import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B17_25961`: parents 25961 … 26088

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 37411
(`brOkD desc 37411`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 37411 25961 26089` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B17_25961
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨34088, by decide⟩, .live ⟨34089, by decide⟩),
  (.live ⟨34090, by decide⟩, .live ⟨34091, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨34092, by decide⟩, .live ⟨34093, by decide⟩),
  (.live ⟨34094, by decide⟩, .live ⟨34095, by decide⟩),
  (.live ⟨34096, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨34097, by decide⟩, .live ⟨34098, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨34099, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨34100, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨34101, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false,true]⟩ [false,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true]),
  (.live ⟨34102, by decide⟩, .live ⟨34103, by decide⟩),
  (.live ⟨34104, by decide⟩, .live ⟨34105, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨34106, by decide⟩, .live ⟨34107, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨34108, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨34109, by decide⟩, .live ⟨34110, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false,true,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨34111, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨34112, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false,true]⟩ [false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true,true,true,false]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨34113, by decide⟩, .live ⟨34114, by decide⟩),
  (.live ⟨34115, by decide⟩, .live ⟨34116, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨34117, by decide⟩, .live ⟨34118, by decide⟩),
  (.live ⟨34119, by decide⟩, .live ⟨34120, by decide⟩),
  (.live ⟨34121, by decide⟩, .live ⟨34122, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,false], .live ⟨34123, by decide⟩),
  (.live ⟨34124, by decide⟩, .live ⟨34125, by decide⟩),
  (.live ⟨34126, by decide⟩, .live ⟨34127, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,true,true,true]⟩ [false,true,true,false,false,true,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,false], .live ⟨34128, by decide⟩),
  (.live ⟨34129, by decide⟩, .live ⟨34130, by decide⟩),
  (.live ⟨34131, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨34132, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,false,false,true,true,false], .live ⟨34133, by decide⟩),
  (.live ⟨34134, by decide⟩, .live ⟨34135, by decide⟩),
  (.live ⟨34136, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨34137, by decide⟩, .live ⟨34138, by decide⟩),
  (.live ⟨34139, by decide⟩, .live ⟨34140, by decide⟩),
  (.live ⟨34141, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨34142, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨34143, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨34144, by decide⟩, .live ⟨34145, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨34146, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,true,true,false,false]⟩ [false,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨34147, by decide⟩, .live ⟨34148, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨34149, by decide⟩),
  (.live ⟨34150, by decide⟩, .live ⟨34151, by decide⟩),
  (.live ⟨34152, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨34153, by decide⟩, .live ⟨34154, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨34155, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨34156, by decide⟩, .live ⟨34157, by decide⟩),
  (.live ⟨34158, by decide⟩, .live ⟨34159, by decide⟩),
  (.live ⟨34160, by decide⟩, .live ⟨34161, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,true,false], .live ⟨34162, by decide⟩),
  (.live ⟨34163, by decide⟩, .live ⟨34164, by decide⟩),
  (.live ⟨34165, by decide⟩, .live ⟨34166, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨34167, by decide⟩),
  (.live ⟨34168, by decide⟩, .live ⟨34169, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨34170, by decide⟩, .live ⟨34171, by decide⟩),
  (.live ⟨34172, by decide⟩, .live ⟨34173, by decide⟩),
  (.live ⟨34174, by decide⟩, .live ⟨34175, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34176, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨34177, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .live ⟨34178, by decide⟩),
  (.live ⟨34179, by decide⟩, .live ⟨34180, by decide⟩),
  (.live ⟨34181, by decide⟩, .live ⟨34182, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨34183, by decide⟩),
  (.live ⟨34184, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨34185, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨34186, by decide⟩, .live ⟨34187, by decide⟩),
  (.live ⟨34188, by decide⟩, .live ⟨34189, by decide⟩),
  (.live ⟨34190, by decide⟩, .live ⟨34191, by decide⟩),
  (.live ⟨34192, by decide⟩, .live ⟨34193, by decide⟩),
  (.live ⟨34194, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨34195, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨34196, by decide⟩, .live ⟨34197, by decide⟩),
  (.live ⟨34198, by decide⟩, .live ⟨34199, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨34200, by decide⟩, .live ⟨34201, by decide⟩),
  (.live ⟨34202, by decide⟩, .live ⟨34203, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false,true]⟩ [false,true,true,false,false,true,true,true,false,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.live ⟨34204, by decide⟩, .live ⟨34205, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨34206, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,true,false,false]⟩ [false,true,true,false,false,true,true,true,false,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨34207, by decide⟩, .live ⟨34208, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨34209, by decide⟩),
  (.live ⟨34210, by decide⟩, .live ⟨34211, by decide⟩),
  (.live ⟨34212, by decide⟩, .live ⟨34213, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨34214, by decide⟩, .live ⟨34215, by decide⟩),
  (.live ⟨34216, by decide⟩, .live ⟨34217, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨34218, by decide⟩),
  (.live ⟨34219, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,false]⟩ [true,false,false,true,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨34220, by decide⟩, .live ⟨34221, by decide⟩),
  (.live ⟨34222, by decide⟩, .live ⟨34223, by decide⟩),
  (.live ⟨34224, by decide⟩, .live ⟨34225, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨34226, by decide⟩, .live ⟨34227, by decide⟩),
  (.live ⟨34228, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨34229, by decide⟩, .live ⟨34230, by decide⟩),
  (.live ⟨34231, by decide⟩, .live ⟨34232, by decide⟩),
  (.live ⟨34233, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨34234, by decide⟩, .live ⟨34235, by decide⟩),
  (.live ⟨34236, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨34237, by decide⟩, .live ⟨34238, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨34239, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨34240, by decide⟩, .live ⟨34241, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨34242, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨34243, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 25961) (.missing, .missing)
def part0 : List ℕ := [25961, 25962, 25963, 25964, 25965, 25966, 25967, 25968, 25969, 25970, 25971, 25972, 25973, 25974, 25975, 25976]
def part1 : List ℕ := [25977, 25978, 25979, 25980, 25981, 25982, 25983, 25984, 25985, 25986, 25987, 25988, 25989, 25990, 25991, 25992]
def part2 : List ℕ := [25993, 25994, 25995, 25996, 25997, 25998, 25999, 26000, 26001, 26002, 26003, 26004, 26005, 26006, 26007, 26008]
def part3 : List ℕ := [26009, 26010, 26011, 26012, 26013, 26014, 26015, 26016, 26017, 26018, 26019, 26020, 26021, 26022, 26023, 26024]
def part4 : List ℕ := [26025, 26026, 26027, 26028, 26029, 26030, 26031, 26032, 26033, 26034, 26035, 26036, 26037, 26038, 26039, 26040]
def part5 : List ℕ := [26041, 26042, 26043, 26044, 26045, 26046, 26047, 26048, 26049, 26050, 26051, 26052, 26053, 26054, 26055, 26056]
def part6 : List ℕ := [26057, 26058, 26059, 26060, 26061, 26062, 26063, 26064, 26065, 26066, 26067, 26068, 26069, 26070, 26071, 26072]
def part7 : List ℕ := [26073, 26074, 26075, 26076, 26077, 26078, 26079, 26080, 26081, 26082, 26083, 26084, 26085, 26086, 26087, 26088]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 25961 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 37411) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 37411) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 37411) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 37411) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 37411) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 37411) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 37411) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 37411) = true := by decide +kernel
theorem chunk_checked : (List.range' 25961 128).all (brOkD desc 37411) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 37411) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 37411) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 37411) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 37411) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 37411) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 37411) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 37411) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 37411 25961 26089 := isem_of_all desc 37411 25961 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B17_25961
