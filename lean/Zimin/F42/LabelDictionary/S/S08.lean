import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S08: the check (S) of the labels of ranks 1024 … 1151

The check (S) for the literal part `Parts.lab08`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S08
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 5078, 6003), (1, 23939, 26730), (2, 57477, 59973), (3, 3137, 3756), (4, 17256, 19573), (5, 49289, 52246), (6, 1870, 2267), (7, 11932, 13744)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 40502, 43670), (9, 1078, 1323), (10, 31834, 34954), (11, 23943, 26749), (12, 17259, 19588), (13, 11934, 13754), (14, 7932, 9272), (15, 64425, 66318)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 57480, 59982), (17, 49292, 52259), (18, 40505, 43686), (19, 11936, 13758), (20, 40506, 43690), (21, 69741, 71032), (22, 7934, 9275), (23, 31838, 34967)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 64428, 66329), (25, 5083, 6017), (26, 23948, 26762), (27, 57484, 59997), (28, 3141, 3765), (29, 17265, 19602), (30, 49297, 52278), (31, 1873, 2273)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 40510, 43714), (33, 31842, 34986), (34, 23951, 26777), (35, 17267, 19612), (36, 11941, 13774), (37, 69743, 71037), (38, 64431, 66338), (39, 57487, 60010)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 49300, 52294), (41, 17269, 19616), (42, 49301, 52298), (43, 73390, 74160), (44, 11943, 13777), (45, 40514, 43727), (46, 69746, 71048), (47, 7939, 9289)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 31847, 34999), (49, 64435, 66353), (50, 5087, 6026), (51, 23957, 26791), (52, 57492, 60029), (53, 3144, 3771), (54, 49305, 52322), (55, 40518, 43746)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 31850, 35014), (57, 23959, 26801), (58, 17274, 19632), (59, 73392, 74165), (60, 69749, 71057), (61, 64438, 66366), (62, 57495, 60045), (63, 23961, 26805)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 57496, 60051), (65, 64440, 66375), (66, 69751, 71067), (67, 73394, 74176), (68, 17276, 19635), (69, 7943, 9298), (70, 31856, 35033), (71, 40526, 43772)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 49315, 52354), (73, 57503, 60074), (74, 17279, 19643), (75, 11951, 13796), (76, 49321, 52363), (77, 57506, 60084), (78, 64446, 66406), (79, 69754, 71092)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 5091, 6034), (81, 31866, 35054), (82, 40537, 43796), (83, 49325, 52378), (84, 57509, 60098), (85, 1876, 2279), (86, 57510, 60159), (87, 40541, 43844)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 49329, 52436), (89, 31872, 35096), (90, 17285, 19674), (91, 57511, 60170), (92, 31874, 35101), (93, 49331, 52447), (94, 23978, 26868), (95, 11956, 13818)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 64448, 66495), (97, 49333, 52456), (98, 57514, 60183), (99, 40548, 43865), (100, 23980, 26874), (101, 64449, 66506), (102, 40550, 43870), (103, 57516, 60194)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 31880, 35116), (105, 17290, 19684), (106, 69755, 71183), (107, 57518, 60203), (108, 64452, 66519), (109, 49340, 52477), (110, 31882, 35122), (111, 69756, 71194)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 49342, 52482), (113, 64454, 66530), (114, 40556, 43885), (115, 23985, 26884), (116, 73395, 74280), (117, 64456, 66539), (118, 69759, 71207), (119, 57525, 60224)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 40558, 43891), (121, 73396, 74291), (122, 57527, 60229), (123, 69761, 71218), (124, 49348, 52497), (125, 31887, 35132), (126, 17294, 19690), (127, 49349, 52505)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab08 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab08 wordAt3) = true :=
  (all_append_true (sRow Parts.lab08 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab08 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab08 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab08 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab08 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab08 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab08 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab08 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab08 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab08 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab08 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab08 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab08 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab08 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab08 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab08.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab08.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab08, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S08
