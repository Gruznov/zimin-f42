import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B16_15755`: parents 15755 … 15882

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 28897
(`brOkD desc 28897`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 28897 15755 15883` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B16_15755
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨22073, by decide⟩, .live ⟨22074, by decide⟩),
  (.live ⟨22075, by decide⟩, .live ⟨22076, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨22077, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,true,false,true,false], .live ⟨22078, by decide⟩),
  (.live ⟨22079, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨22080, by decide⟩, .live ⟨22081, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,false], .live ⟨22082, by decide⟩),
  (.live ⟨22083, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨22084, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,true,true,true,false,true,false], .live ⟨22085, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,false,false,true,false], .live ⟨22086, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨22087, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,false,true,true,true]⟩ [false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false], .live ⟨22088, by decide⟩),
  (.live ⟨22089, by decide⟩, .live ⟨22090, by decide⟩),
  (.live ⟨22091, by decide⟩, .live ⟨22092, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨22093, by decide⟩),
  (.live ⟨22094, by decide⟩, .live ⟨22095, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,false,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,false,true,true,true,false,false,true,false], .live ⟨22096, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨22097, by decide⟩),
  (.live ⟨22098, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨22099, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨22100, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,false], .live ⟨22101, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false], .live ⟨22102, by decide⟩),
  (.live ⟨22103, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨22104, by decide⟩, .live ⟨22105, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨22106, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,false], .live ⟨22107, by decide⟩),
  (.live ⟨22108, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨22109, by decide⟩, .live ⟨22110, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true,true,true,false]⟩ [false,true,false,false,false,false,true,true,true,true,true,true,false,false,true,false], .live ⟨22111, by decide⟩),
  (.live ⟨22112, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .live ⟨22113, by decide⟩),
  (.live ⟨22114, by decide⟩, .live ⟨22115, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true]⟩ [false,true,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,false,true,true,true,true]⟩ [false,true,false,false,false,true,true,false,false,true,true,true,true,false,true,false], .live ⟨22116, by decide⟩),
  (.live ⟨22117, by decide⟩, .live ⟨22118, by decide⟩),
  (.live ⟨22119, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨22120, by decide⟩, .live ⟨22121, by decide⟩),
  (.live ⟨22122, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨22123, by decide⟩, .live ⟨22124, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true,true,true,false]⟩ [false,true,false,false,false,true,true,false,true,true,true,true,false,false,true,false], .live ⟨22125, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,false], .live ⟨22126, by decide⟩),
  (.live ⟨22127, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,false,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,true,false,false,true,false], .live ⟨22128, by decide⟩),
  (.live ⟨22129, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨22130, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨22131, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,false], .live ⟨22132, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,false,true,true,false,true,false], .live ⟨22133, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,false,true,true,false]⟩ [false,true,false,false,false,true,true,true,true,false,true,true,false,false,true,false], .live ⟨22134, by decide⟩),
  (.live ⟨22135, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.live ⟨22136, by decide⟩, .live ⟨22137, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,false], .live ⟨22138, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,true,false,true,false], .live ⟨22139, by decide⟩),
  (.live ⟨22140, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨22141, by decide⟩, .live ⟨22142, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,false,true,true,false,true,false], .live ⟨22143, by decide⟩),
  (.live ⟨22144, by decide⟩, .live ⟨22145, by decide⟩),
  (.live ⟨22146, by decide⟩, .live ⟨22147, by decide⟩),
  (.live ⟨22148, by decide⟩, .live ⟨22149, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,true]⟩ [false,true,false,false,false,false,false,true,true,true,false,true,false], .live ⟨22150, by decide⟩),
  (.live ⟨22151, by decide⟩, .live ⟨22152, by decide⟩),
  (.live ⟨22153, by decide⟩, .live ⟨22154, by decide⟩),
  (.live ⟨22155, by decide⟩, .live ⟨22156, by decide⟩),
  (.live ⟨22157, by decide⟩, .live ⟨22158, by decide⟩),
  (.live ⟨22159, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,true,false,true,false], .live ⟨22160, by decide⟩),
  (.live ⟨22161, by decide⟩, .live ⟨22162, by decide⟩),
  (.live ⟨22163, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,false,true,true]⟩ [false,true,false,false,false,true,true,false,true,true,false,true,false], .live ⟨22164, by decide⟩),
  (.live ⟨22165, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨22166, by decide⟩, .live ⟨22167, by decide⟩),
  (.live ⟨22168, by decide⟩, .live ⟨22169, by decide⟩),
  (.live ⟨22170, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,true,false,true,false], .live ⟨22171, by decide⟩),
  (.live ⟨22172, by decide⟩, .live ⟨22173, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨22174, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨22175, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨22176, by decide⟩),
  (.live ⟨22177, by decide⟩, .live ⟨22178, by decide⟩),
  (.live ⟨22179, by decide⟩, .live ⟨22180, by decide⟩),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨22181, by decide⟩),
  (.live ⟨22182, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true]⟩ [true,false,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨22183, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨22184, by decide⟩, .live ⟨22185, by decide⟩),
  (.live ⟨22186, by decide⟩, .live ⟨22187, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,false,true,false], .live ⟨22188, by decide⟩),
  (.live ⟨22189, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨22190, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,false,true,true]⟩ [false,true,false,false,true,true,true,false,true,true,false,true,false], .live ⟨22191, by decide⟩),
  (.live ⟨22192, by decide⟩, .live ⟨22193, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,true,false,false,false,true,false], .live ⟨22194, by decide⟩),
  (.live ⟨22195, by decide⟩, .live ⟨22196, by decide⟩),
  (.live ⟨22197, by decide⟩, .live ⟨22198, by decide⟩),
  (.live ⟨22199, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨22200, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true]⟩ [true,false,false,true,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,true,false,true,false], .live ⟨22201, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨22202, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨22203, by decide⟩),
  (.live ⟨22204, by decide⟩, .live ⟨22205, by decide⟩),
  (.live ⟨22206, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,true,true]⟩ [true,false,true,true,false,false,false,true,true,true,false,true]),
  (.live ⟨22207, by decide⟩, .live ⟨22208, by decide⟩),
  (.live ⟨22209, by decide⟩, .live ⟨22210, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,true,true,false,false]⟩ [false,true,false,true,true,false,true,true,false,false,false,true,false], .live ⟨22211, by decide⟩),
  (.live ⟨22212, by decide⟩, .live ⟨22213, by decide⟩),
  (.live ⟨22214, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨22215, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨22216, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨22217, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,false,true,false], .live ⟨22218, by decide⟩),
  (.live ⟨22219, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨22220, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,true]⟩ [true,false,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨22221, by decide⟩, .live ⟨22222, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,true,false], .live ⟨22223, by decide⟩),
  (.live ⟨22224, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨22225, by decide⟩, .live ⟨22226, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,true,false], .live ⟨22227, by decide⟩),
  (.live ⟨22228, by decide⟩, .live ⟨22229, by decide⟩),
  (.live ⟨22230, by decide⟩, .live ⟨22231, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 15755) (.missing, .missing)
def part0 : List ℕ := [15755, 15756, 15757, 15758, 15759, 15760, 15761, 15762, 15763, 15764, 15765, 15766, 15767, 15768, 15769, 15770]
def part1 : List ℕ := [15771, 15772, 15773, 15774, 15775, 15776, 15777, 15778, 15779, 15780, 15781, 15782, 15783, 15784, 15785, 15786]
def part2 : List ℕ := [15787, 15788, 15789, 15790, 15791, 15792, 15793, 15794, 15795, 15796, 15797, 15798, 15799, 15800, 15801, 15802]
def part3 : List ℕ := [15803, 15804, 15805, 15806, 15807, 15808, 15809, 15810, 15811, 15812, 15813, 15814, 15815, 15816, 15817, 15818]
def part4 : List ℕ := [15819, 15820, 15821, 15822, 15823, 15824, 15825, 15826, 15827, 15828, 15829, 15830, 15831, 15832, 15833, 15834]
def part5 : List ℕ := [15835, 15836, 15837, 15838, 15839, 15840, 15841, 15842, 15843, 15844, 15845, 15846, 15847, 15848, 15849, 15850]
def part6 : List ℕ := [15851, 15852, 15853, 15854, 15855, 15856, 15857, 15858, 15859, 15860, 15861, 15862, 15863, 15864, 15865, 15866]
def part7 : List ℕ := [15867, 15868, 15869, 15870, 15871, 15872, 15873, 15874, 15875, 15876, 15877, 15878, 15879, 15880, 15881, 15882]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 15755 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 28897) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 28897) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 28897) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 28897) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 28897) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 28897) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 28897) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 28897) = true := by decide +kernel
theorem chunk_checked : (List.range' 15755 128).all (brOkD desc 28897) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 28897) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 28897) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 28897) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 28897) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 28897) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 28897) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 28897) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 28897 15755 15883 := isem_of_all desc 28897 15755 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B16_15755
