import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_10159`: parents 10159 … 10262

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 7 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 10159 10263` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_10159
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨14968, by decide⟩),
  (.live ⟨14969, by decide⟩, .live ⟨14970, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨14971, by decide⟩),
  (.live ⟨14972, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨14973, by decide⟩, .live ⟨14974, by decide⟩),
  (.live ⟨14975, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨14976, by decide⟩, .live ⟨14977, by decide⟩),
  (.live ⟨14978, by decide⟩, .live ⟨14979, by decide⟩),
  (.live ⟨14980, by decide⟩, .live ⟨14981, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨14982, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨14983, by decide⟩, .live ⟨14984, by decide⟩),
  (.live ⟨14985, by decide⟩, .live ⟨14986, by decide⟩),
  (.live ⟨14987, by decide⟩, .live ⟨14988, by decide⟩),
  (.live ⟨14989, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨14990, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨14991, by decide⟩, .live ⟨14992, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨14993, by decide⟩),
  (.live ⟨14994, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨14995, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨14996, by decide⟩),
  (.live ⟨14997, by decide⟩, .live ⟨14998, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨14999, by decide⟩),
  (.live ⟨15000, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨15001, by decide⟩, .live ⟨15002, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨15003, by decide⟩),
  (.live ⟨15004, by decide⟩, .live ⟨15005, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨15006, by decide⟩),
  (.live ⟨15007, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨15008, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨15009, by decide⟩, .live ⟨15010, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨15011, by decide⟩),
  (.live ⟨15012, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨15013, by decide⟩),
  (.live ⟨15014, by decide⟩, .live ⟨15015, by decide⟩),
  (.live ⟨15016, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨15017, by decide⟩),
  (.live ⟨15018, by decide⟩, .live ⟨15019, by decide⟩),
  (.live ⟨15020, by decide⟩, .live ⟨15021, by decide⟩),
  (.live ⟨15022, by decide⟩, .live ⟨15023, by decide⟩),
  (.live ⟨15024, by decide⟩, .live ⟨15025, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨15026, by decide⟩),
  (.live ⟨15027, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨15028, by decide⟩, .live ⟨15029, by decide⟩),
  (.live ⟨15030, by decide⟩, .live ⟨15031, by decide⟩),
  (.live ⟨15032, by decide⟩, .live ⟨15033, by decide⟩),
  (.live ⟨15034, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨15035, by decide⟩),
  (.live ⟨15036, by decide⟩, .live ⟨15037, by decide⟩),
  (.live ⟨15038, by decide⟩, .live ⟨15039, by decide⟩),
  (.live ⟨15040, by decide⟩, .live ⟨15041, by decide⟩),
  (.live ⟨15042, by decide⟩, .live ⟨15043, by decide⟩),
  (.live ⟨15044, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨15045, by decide⟩),
  (.live ⟨15046, by decide⟩, .live ⟨15047, by decide⟩),
  (.live ⟨15048, by decide⟩, .live ⟨15049, by decide⟩),
  (.live ⟨15050, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨15051, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨15052, by decide⟩),
  (.live ⟨15053, by decide⟩, .live ⟨15054, by decide⟩),
  (.live ⟨15055, by decide⟩, .live ⟨15056, by decide⟩),
  (.live ⟨15057, by decide⟩, .live ⟨15058, by decide⟩),
  (.live ⟨15059, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨15060, by decide⟩, .live ⟨15061, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨15062, by decide⟩),
  (.live ⟨15063, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨15064, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨15065, by decide⟩),
  (.live ⟨15066, by decide⟩, .live ⟨15067, by decide⟩),
  (.live ⟨15068, by decide⟩, .live ⟨15069, by decide⟩),
  (.live ⟨15070, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨15071, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨15072, by decide⟩),
  (.live ⟨15073, by decide⟩, .live ⟨15074, by decide⟩),
  (.live ⟨15075, by decide⟩, .live ⟨15076, by decide⟩),
  (.live ⟨15077, by decide⟩, .live ⟨15078, by decide⟩),
  (.live ⟨15079, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨15080, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨15081, by decide⟩, .live ⟨15082, by decide⟩),
  (.live ⟨15083, by decide⟩, .live ⟨15084, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨15085, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨15086, by decide⟩),
  (.live ⟨15087, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨15088, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨15089, by decide⟩, .live ⟨15090, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨15091, by decide⟩),
  (.live ⟨15092, by decide⟩, .live ⟨15093, by decide⟩),
  (.live ⟨15094, by decide⟩, .live ⟨15095, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨15096, by decide⟩),
  (.live ⟨15097, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨15098, by decide⟩, .live ⟨15099, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨15100, by decide⟩),
  (.live ⟨15101, by decide⟩, .live ⟨15102, by decide⟩),
  (.live ⟨15103, by decide⟩, .live ⟨15104, by decide⟩),
  (.live ⟨15105, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨15106, by decide⟩, .live ⟨15107, by decide⟩),
  (.live ⟨15108, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨15109, by decide⟩, .live ⟨15110, by decide⟩),
  (.live ⟨15111, by decide⟩, .live ⟨15112, by decide⟩),
  (.live ⟨15113, by decide⟩, .live ⟨15114, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 10159 < data.size then data[k - 10159]'h else (.missing, .missing)
def part0 : List ℕ := [10159, 10160, 10161, 10162, 10163, 10164, 10165, 10166, 10167, 10168, 10169, 10170, 10171, 10172, 10173, 10174]
def part1 : List ℕ := [10175, 10176, 10177, 10178, 10179, 10180, 10181, 10182, 10183, 10184, 10185, 10186, 10187, 10188, 10189, 10190]
def part2 : List ℕ := [10191, 10192, 10193, 10194, 10195, 10196, 10197, 10198, 10199, 10200, 10201, 10202, 10203, 10204, 10205, 10206]
def part3 : List ℕ := [10207, 10208, 10209, 10210, 10211, 10212, 10213, 10214, 10215, 10216, 10217, 10218, 10219, 10220, 10221, 10222]
def part4 : List ℕ := [10223, 10224, 10225, 10226, 10227, 10228, 10229, 10230, 10231, 10232, 10233, 10234, 10235, 10236, 10237, 10238]
def part5 : List ℕ := [10239, 10240, 10241, 10242, 10243, 10244, 10245, 10246, 10247, 10248, 10249, 10250, 10251, 10252, 10253, 10254]
def part6 : List ℕ := [10255, 10256, 10257, 10258, 10259, 10260, 10261, 10262]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6))))))
theorem parts_exact : allParts = List.range' 10159 104 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 10159 104).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6)))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6)))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6)).mpr ⟨part5_checked, part6_checked⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 10159 10263 := isem_of_all desc 15115 10159 104 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_10159
