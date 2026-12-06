import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_07983`: parents 7983 … 8110

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 7983 8111` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_07983
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨12005, by decide⟩, .live ⟨12006, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,false,true,false]⟩ [false,true,true,false,false,false,true,false,false,true,false,false,true,true,false], .live ⟨12007, by decide⟩),
  (.live ⟨12008, by decide⟩, .live ⟨12009, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨12010, by decide⟩),
  (.live ⟨12011, by decide⟩, .live ⟨12012, by decide⟩),
  (.live ⟨12013, by decide⟩, .live ⟨12014, by decide⟩),
  (.live ⟨12015, by decide⟩, .live ⟨12016, by decide⟩),
  (.live ⟨12017, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨12018, by decide⟩, .live ⟨12019, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨12020, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨12021, by decide⟩),
  (.live ⟨12022, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨12023, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨12024, by decide⟩),
  (.live ⟨12025, by decide⟩, .live ⟨12026, by decide⟩),
  (.live ⟨12027, by decide⟩, .live ⟨12028, by decide⟩),
  (.live ⟨12029, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,false,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨12030, by decide⟩, .live ⟨12031, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,false]⟩ [false,true,true,false,false,false,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨12032, by decide⟩),
  (.live ⟨12033, by decide⟩, .live ⟨12034, by decide⟩),
  (.live ⟨12035, by decide⟩, .live ⟨12036, by decide⟩),
  (.live ⟨12037, by decide⟩, .live ⟨12038, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨12039, by decide⟩),
  (.live ⟨12040, by decide⟩, .live ⟨12041, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,false,false,true,true,false], .live ⟨12042, by decide⟩),
  (.live ⟨12043, by decide⟩, .live ⟨12044, by decide⟩),
  (.live ⟨12045, by decide⟩, .live ⟨12046, by decide⟩),
  (.live ⟨12047, by decide⟩, .live ⟨12048, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true]⟩ [false,true,false,false,false,true,true,true,false,true,false], .live ⟨12049, by decide⟩),
  (.live ⟨12050, by decide⟩, .live ⟨12051, by decide⟩),
  (.live ⟨12052, by decide⟩, .live ⟨12053, by decide⟩),
  (.live ⟨12054, by decide⟩, .live ⟨12055, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨12056, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,false,false]⟩ [false,true,true,false,false,true,false,false,true,false,false,false,true,true,false], .live ⟨12057, by decide⟩),
  (.live ⟨12058, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨12059, by decide⟩, .live ⟨12060, by decide⟩),
  (.live ⟨12061, by decide⟩, .live ⟨12062, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,true,true,true]⟩ [false,true,true,false,false,true,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨12063, by decide⟩, .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨12064, by decide⟩),
  (.live ⟨12065, by decide⟩, .live ⟨12066, by decide⟩),
  (.live ⟨12067, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨12068, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨12069, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true,false,false,false]⟩ [false,true,true,false,false,true,false,true,false,false,false,false,true,true,false], .live ⟨12070, by decide⟩),
  (.live ⟨12071, by decide⟩, .live ⟨12072, by decide⟩),
  (.live ⟨12073, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,false,false,true]),
  (.live ⟨12074, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨12075, by decide⟩, .live ⟨12076, by decide⟩),
  (.live ⟨12077, by decide⟩, .live ⟨12078, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false]⟩ [false,true,false,true,true,true,false,false,false,true,false], .live ⟨12079, by decide⟩),
  (.live ⟨12080, by decide⟩, .live ⟨12081, by decide⟩),
  (.live ⟨12082, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,false,false,true]),
  (.live ⟨12083, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨12084, by decide⟩, .live ⟨12085, by decide⟩),
  (.live ⟨12086, by decide⟩, .live ⟨12087, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .live ⟨12088, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨12089, by decide⟩, .live ⟨12090, by decide⟩),
  (.live ⟨12091, by decide⟩, .live ⟨12092, by decide⟩),
  (.live ⟨12093, by decide⟩, .live ⟨12094, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true]⟩ [false,true,true,false,false,false,true,false,true,true,false], .live ⟨12095, by decide⟩),
  (.live ⟨12096, by decide⟩, .live ⟨12097, by decide⟩),
  (.live ⟨12098, by decide⟩, .live ⟨12099, by decide⟩),
  (.live ⟨12100, by decide⟩, .live ⟨12101, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12102, by decide⟩),
  (.live ⟨12103, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨12104, by decide⟩),
  (.live ⟨12105, by decide⟩, .live ⟨12106, by decide⟩),
  (.live ⟨12107, by decide⟩, .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨12108, by decide⟩, .live ⟨12109, by decide⟩),
  (.live ⟨12110, by decide⟩, .live ⟨12111, by decide⟩),
  (.live ⟨12112, by decide⟩, .live ⟨12113, by decide⟩),
  (.live ⟨12114, by decide⟩, .live ⟨12115, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨12116, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false]⟩ [false,true,true,false,true,false,false,false,true,true,false], .live ⟨12117, by decide⟩),
  (.live ⟨12118, by decide⟩, .live ⟨12119, by decide⟩),
  (.live ⟨12120, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨12121, by decide⟩, .live ⟨12122, by decide⟩),
  (.live ⟨12123, by decide⟩, .live ⟨12124, by decide⟩),
  (.live ⟨12125, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,false,false,true]),
  (.live ⟨12126, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨12127, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨12128, by decide⟩),
  (.live ⟨12129, by decide⟩, .live ⟨12130, by decide⟩),
  (.live ⟨12131, by decide⟩, .live ⟨12132, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,false,false,false]⟩ [false,true,true,false,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨12133, by decide⟩, .live ⟨12134, by decide⟩),
  (.live ⟨12135, by decide⟩, .live ⟨12136, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨12137, by decide⟩),
  (.live ⟨12138, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,false]⟩ [true,false,false,true,true,true,false,true,false,true,false,false,true]),
  (.live ⟨12139, by decide⟩, .live ⟨12140, by decide⟩),
  (.live ⟨12141, by decide⟩, .live ⟨12142, by decide⟩),
  (.live ⟨12143, by decide⟩, .live ⟨12144, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,false]⟩ [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨12145, by decide⟩, .live ⟨12146, by decide⟩),
  (.live ⟨12147, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,false,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.live ⟨12148, by decide⟩, .live ⟨12149, by decide⟩),
  (.live ⟨12150, by decide⟩, .live ⟨12151, by decide⟩),
  (.live ⟨12152, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,true,false]⟩ [true,false,false,true,true,true,true,true,false,true,false,false,true]),
  (.live ⟨12153, by decide⟩, .live ⟨12154, by decide⟩),
  (.live ⟨12155, by decide⟩, .live ⟨12156, by decide⟩),
  (.live ⟨12157, by decide⟩, .live ⟨12158, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨12159, by decide⟩, .live ⟨12160, by decide⟩),
  (.live ⟨12161, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true,true]⟩ [true,false,true,false,false,false,false,false,true,true,true,false,true]),
  (.live ⟨12162, by decide⟩, .live ⟨12163, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨12164, by decide⟩),
  (.live ⟨12165, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true,true,true]⟩ [true,false,true,false,false,false,false,true,true,true,true,false,true]),
  (.live ⟨12166, by decide⟩, .live ⟨12167, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,true,false]⟩ [false,true,false,false,false,true,true,true,false,false,true,false], .live ⟨12168, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨12169, by decide⟩),
  (.live ⟨12170, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,true,true]⟩ [true,false,true,false,false,false,true,true,true,true,true,false,true]),
  (.live ⟨12171, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨12172, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨12173, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false,false,false]⟩ [false,true,true,false,true,false,false,true,false,false,false,false,true,true,false], .live ⟨12174, by decide⟩),
  (.live ⟨12175, by decide⟩, .live ⟨12176, by decide⟩),
  (.live ⟨12177, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true,true]⟩ [true,false,true,false,false,true,false,false,true,true,true,false,true]),
  (.live ⟨12178, by decide⟩, .live ⟨12179, by decide⟩),
  (.live ⟨12180, by decide⟩, .live ⟨12181, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 7983 < data.size then data[k - 7983]'h else (.missing, .missing)
def part0 : List ℕ := [7983, 7984, 7985, 7986, 7987, 7988, 7989, 7990, 7991, 7992, 7993, 7994, 7995, 7996, 7997, 7998]
def part1 : List ℕ := [7999, 8000, 8001, 8002, 8003, 8004, 8005, 8006, 8007, 8008, 8009, 8010, 8011, 8012, 8013, 8014]
def part2 : List ℕ := [8015, 8016, 8017, 8018, 8019, 8020, 8021, 8022, 8023, 8024, 8025, 8026, 8027, 8028, 8029, 8030]
def part3 : List ℕ := [8031, 8032, 8033, 8034, 8035, 8036, 8037, 8038, 8039, 8040, 8041, 8042, 8043, 8044, 8045, 8046]
def part4 : List ℕ := [8047, 8048, 8049, 8050, 8051, 8052, 8053, 8054, 8055, 8056, 8057, 8058, 8059, 8060, 8061, 8062]
def part5 : List ℕ := [8063, 8064, 8065, 8066, 8067, 8068, 8069, 8070, 8071, 8072, 8073, 8074, 8075, 8076, 8077, 8078]
def part6 : List ℕ := [8079, 8080, 8081, 8082, 8083, 8084, 8085, 8086, 8087, 8088, 8089, 8090, 8091, 8092, 8093, 8094]
def part7 : List ℕ := [8095, 8096, 8097, 8098, 8099, 8100, 8101, 8102, 8103, 8104, 8105, 8106, 8107, 8108, 8109, 8110]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 7983 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 7983 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 7983 8111 := isem_of_all desc 15115 7983 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_07983
