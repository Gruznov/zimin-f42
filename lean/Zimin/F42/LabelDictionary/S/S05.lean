import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S05: the check (S) of the labels of ranks 640 … 767

The check (S) for the literal part `Parts.lab05`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S05
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 1030, 1215), (1, 7724, 8743), (2, 31399, 33781), (3, 4931, 5641), (4, 23546, 25686), (5, 3032, 3507), (6, 16921, 18706), (7, 40063, 42509)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 11662, 13057), (9, 31403, 33794), (10, 1799, 2103), (11, 11663, 13063), (12, 40065, 42517), (13, 7728, 8757), (14, 31405, 33804), (15, 4934, 5651)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 23551, 25715), (17, 48879, 51192), (18, 16926, 18725), (19, 40069, 42530), (20, 3035, 3513), (21, 16927, 18731), (22, 48881, 51200), (23, 11667, 13077)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 40071, 42540), (25, 7731, 8767), (26, 31410, 33833), (27, 57128, 59111), (28, 23556, 25734), (29, 48885, 51213), (30, 4937, 5657), (31, 23557, 25740)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 57130, 59119), (33, 16931, 18745), (34, 48887, 51223), (35, 309, 372), (36, 161, 197), (37, 4971, 5730), (38, 23669, 25950), (39, 31544, 34078)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 40216, 42804), (41, 49027, 51454), (42, 3060, 3567), (43, 17022, 18925), (44, 23674, 25962), (45, 31549, 34092), (46, 40220, 42818), (47, 1817, 2142)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 11741, 13233), (49, 17027, 18937), (50, 23679, 25976), (51, 31553, 34106), (52, 1043, 1243), (53, 7786, 8889), (54, 11746, 13245), (55, 17032, 18951)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 23683, 25990), (57, 579, 698), (58, 23684, 26020), (59, 57259, 59363), (60, 64260, 65860), (61, 69630, 70726), (62, 73325, 73982), (63, 17035, 18976)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 49032, 51523), (65, 57264, 59375), (66, 64265, 65874), (67, 69634, 70740), (68, 11750, 13266), (69, 40226, 42890), (70, 49037, 51535), (71, 57269, 59389)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 64269, 65888), (73, 7790, 8907), (74, 31560, 34170), (75, 40231, 42902), (76, 49042, 51549), (77, 57273, 59403), (78, 3064, 3582), (79, 57274, 59431)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 49045, 51575), (81, 40235, 42925), (82, 31564, 34190), (83, 64272, 65928), (84, 57277, 59435), (85, 49048, 51580), (86, 40238, 42930), (87, 69637, 70782)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 64275, 65932), (89, 57280, 59440), (90, 49051, 51585), (91, 73328, 74019), (92, 69640, 70786), (93, 64278, 65937), (94, 57283, 59445), (95, 31568, 34196)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 23694, 26051), (97, 17042, 18997), (98, 11755, 13280), (99, 4979, 5759), (100, 40242, 42947), (101, 31571, 34210), (102, 23697, 26063), (103, 17045, 19006)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 7795, 8919), (105, 49054, 51610), (106, 40245, 42961), (107, 31574, 34222), (108, 23700, 26072), (109, 11759, 13290), (110, 57285, 59473), (111, 49057, 51624)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 40248, 42973), (113, 31577, 34231), (114, 17049, 19016), (115, 312, 380), (116, 17050, 19039), (117, 11762, 13311), (118, 7799, 8938), (119, 4983, 5776)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 1822, 2159), (121, 49068, 51668), (122, 40261, 43024), (123, 31588, 34283), (124, 23711, 26124), (125, 57294, 59509), (126, 49071, 51672), (127, 40264, 43029)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab05 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab05 wordAt3) = true :=
  (all_append_true (sRow Parts.lab05 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab05 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab05 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab05 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab05 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab05 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab05 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab05 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab05 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab05 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab05 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab05 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab05 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab05 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab05 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab05.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab05.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab05, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S05
