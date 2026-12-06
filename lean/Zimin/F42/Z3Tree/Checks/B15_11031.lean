import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_11031`: parents 11031 … 11158

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 11031 11159` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_11031
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [true,true,true,false,false,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,true,true,false,false,false,true,false], .live ⟨16072, by decide⟩),
  (.live ⟨16073, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,false,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,false,false,false,true,false], .live ⟨16074, by decide⟩),
  (.live ⟨16075, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨16076, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false,false,true]⟩ [true,false,true,true,true,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨16077, by decide⟩),
  (.live ⟨16078, by decide⟩, .live ⟨16079, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,true,false,false,true,false], .live ⟨16080, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨16081, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,false,false,false,false]⟩ [false,true,false,true,true,true,true,true,false,false,false,false,false,true,false], .live ⟨16082, by decide⟩),
  (.live ⟨16083, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.live ⟨16084, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨16085, by decide⟩, .live ⟨16086, by decide⟩),
  (.live ⟨16087, by decide⟩, .live ⟨16088, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,true,true,false,false,false]⟩ [false,true,false,true,true,true,true,true,true,false,false,false,false,true,false], .live ⟨16089, by decide⟩),
  (.live ⟨16090, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨16091, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨16092, by decide⟩, .live ⟨16093, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,false,true,false]⟩ [false,true,true,false,false,false,false,false,false,true,false,false,true,true,false], .live ⟨16094, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨16095, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨16096, by decide⟩),
  (.live ⟨16097, by decide⟩, .live ⟨16098, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨16099, by decide⟩),
  (.live ⟨16100, by decide⟩, .live ⟨16101, by decide⟩),
  (.live ⟨16102, by decide⟩, .live ⟨16103, by decide⟩),
  (.live ⟨16104, by decide⟩, .live ⟨16105, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨16106, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨16107, by decide⟩),
  (.live ⟨16108, by decide⟩, .live ⟨16109, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨16110, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,false,true]⟩ [false,true,true,false,false,false,false,false,true,false,true,false,true,true,false], .live ⟨16111, by decide⟩),
  (.live ⟨16112, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨16113, by decide⟩, .live ⟨16114, by decide⟩),
  (.live ⟨16115, by decide⟩, .live ⟨16116, by decide⟩),
  (.live ⟨16117, by decide⟩, .live ⟨16118, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false,true,true,true]⟩ [false,true,true,false,false,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨16119, by decide⟩),
  (.live ⟨16120, by decide⟩, .live ⟨16121, by decide⟩),
  (.live ⟨16122, by decide⟩, .live ⟨16123, by decide⟩),
  (.live ⟨16124, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨16125, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,false,true]⟩ [false,true,true,false,false,false,false,true,false,false,true,false,true,true,false], .live ⟨16126, by decide⟩),
  (.live ⟨16127, by decide⟩, .live ⟨16128, by decide⟩),
  (.live ⟨16129, by decide⟩, .live ⟨16130, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,true,false,false,true,true,false], .live ⟨16131, by decide⟩),
  (.live ⟨16132, by decide⟩, .live ⟨16133, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨16134, by decide⟩),
  (.live ⟨16135, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨16136, by decide⟩, .live ⟨16137, by decide⟩),
  (.live ⟨16138, by decide⟩, .live ⟨16139, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,false]⟩ [false,true,true,false,false,false,false,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨16140, by decide⟩),
  (.live ⟨16141, by decide⟩, .live ⟨16142, by decide⟩),
  (.live ⟨16143, by decide⟩, .live ⟨16144, by decide⟩),
  (.live ⟨16145, by decide⟩, .live ⟨16146, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true,true,true,true]⟩ [false,true,true,false,false,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨16147, by decide⟩),
  (.live ⟨16148, by decide⟩, .live ⟨16149, by decide⟩),
  (.live ⟨16150, by decide⟩, .live ⟨16151, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨16152, by decide⟩),
  (.live ⟨16153, by decide⟩, .live ⟨16154, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨16155, by decide⟩),
  (.live ⟨16156, by decide⟩, .live ⟨16157, by decide⟩),
  (.live ⟨16158, by decide⟩, .live ⟨16159, by decide⟩),
  (.live ⟨16160, by decide⟩, .live ⟨16161, by decide⟩),
  (.live ⟨16162, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨16163, by decide⟩, .live ⟨16164, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨16165, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨16166, by decide⟩),
  (.live ⟨16167, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨16168, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨16169, by decide⟩),
  (.live ⟨16170, by decide⟩, .live ⟨16171, by decide⟩),
  (.live ⟨16172, by decide⟩, .live ⟨16173, by decide⟩),
  (.live ⟨16174, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨16175, by decide⟩, .live ⟨16176, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨16177, by decide⟩),
  (.live ⟨16178, by decide⟩, .live ⟨16179, by decide⟩),
  (.live ⟨16180, by decide⟩, .live ⟨16181, by decide⟩),
  (.live ⟨16182, by decide⟩, .live ⟨16183, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨16184, by decide⟩),
  (.live ⟨16185, by decide⟩, .live ⟨16186, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨16187, by decide⟩),
  (.live ⟨16188, by decide⟩, .live ⟨16189, by decide⟩),
  (.live ⟨16190, by decide⟩, .live ⟨16191, by decide⟩),
  (.live ⟨16192, by decide⟩, .live ⟨16193, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,false], .live ⟨16194, by decide⟩),
  (.live ⟨16195, by decide⟩, .live ⟨16196, by decide⟩),
  (.live ⟨16197, by decide⟩, .live ⟨16198, by decide⟩),
  (.live ⟨16199, by decide⟩, .live ⟨16200, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨16201, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .live ⟨16202, by decide⟩),
  (.live ⟨16203, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨16204, by decide⟩, .live ⟨16205, by decide⟩),
  (.live ⟨16206, by decide⟩, .live ⟨16207, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨16208, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨16209, by decide⟩),
  (.live ⟨16210, by decide⟩, .live ⟨16211, by decide⟩),
  (.live ⟨16212, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨16213, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨16214, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,false,true,true,false], .live ⟨16215, by decide⟩),
  (.live ⟨16216, by decide⟩, .live ⟨16217, by decide⟩),
  (.live ⟨16218, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨16219, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨16220, by decide⟩, .live ⟨16221, by decide⟩),
  (.live ⟨16222, by decide⟩, .live ⟨16223, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨16224, by decide⟩),
  (.live ⟨16225, by decide⟩, .live ⟨16226, by decide⟩),
  (.live ⟨16227, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨16228, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨16229, by decide⟩, .live ⟨16230, by decide⟩),
  (.live ⟨16231, by decide⟩, .live ⟨16232, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨16233, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨16234, by decide⟩, .live ⟨16235, by decide⟩),
  (.live ⟨16236, by decide⟩, .live ⟨16237, by decide⟩),
  (.live ⟨16238, by decide⟩, .live ⟨16239, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true]⟩ [false,true,true,false,false,false,true,false,true,true,false], .live ⟨16240, by decide⟩),
  (.live ⟨16241, by decide⟩, .live ⟨16242, by decide⟩),
  (.live ⟨16243, by decide⟩, .live ⟨16244, by decide⟩),
  (.live ⟨16245, by decide⟩, .live ⟨16246, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 11031 < data.size then data[k - 11031]'h else (.missing, .missing)
def part0 : List ℕ := [11031, 11032, 11033, 11034, 11035, 11036, 11037, 11038, 11039, 11040, 11041, 11042, 11043, 11044, 11045, 11046]
def part1 : List ℕ := [11047, 11048, 11049, 11050, 11051, 11052, 11053, 11054, 11055, 11056, 11057, 11058, 11059, 11060, 11061, 11062]
def part2 : List ℕ := [11063, 11064, 11065, 11066, 11067, 11068, 11069, 11070, 11071, 11072, 11073, 11074, 11075, 11076, 11077, 11078]
def part3 : List ℕ := [11079, 11080, 11081, 11082, 11083, 11084, 11085, 11086, 11087, 11088, 11089, 11090, 11091, 11092, 11093, 11094]
def part4 : List ℕ := [11095, 11096, 11097, 11098, 11099, 11100, 11101, 11102, 11103, 11104, 11105, 11106, 11107, 11108, 11109, 11110]
def part5 : List ℕ := [11111, 11112, 11113, 11114, 11115, 11116, 11117, 11118, 11119, 11120, 11121, 11122, 11123, 11124, 11125, 11126]
def part6 : List ℕ := [11127, 11128, 11129, 11130, 11131, 11132, 11133, 11134, 11135, 11136, 11137, 11138, 11139, 11140, 11141, 11142]
def part7 : List ℕ := [11143, 11144, 11145, 11146, 11147, 11148, 11149, 11150, 11151, 11152, 11153, 11154, 11155, 11156, 11157, 11158]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 11031 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 11031 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 11031 11159 := isem_of_all desc 21353 11031 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_11031
