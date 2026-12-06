import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S19: the check (S) of the labels of ranks 2432 … 2559

The check (S) for the literal part `Parts.lab19`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S19
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 43187, 39974), (1, 13434, 11600), (2, 74037, 73267), (3, 51800, 48803), (4, 19198, 16851), (5, 51801, 48807), (6, 59598, 57075), (7, 66030, 64123)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 70834, 69540), (9, 13436, 11603), (10, 19200, 16855), (11, 26298, 23472), (12, 34465, 31321), (13, 43191, 39987), (14, 2184, 1784), (15, 51804, 48823)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 19202, 16865), (17, 3636, 3012), (18, 59601, 57088), (19, 26301, 23487), (20, 5838, 4904), (21, 66033, 64132), (22, 34469, 31340), (23, 9031, 7690)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 70836, 69545), (25, 43195, 40011), (26, 13441, 11619), (27, 43196, 40015), (28, 51809, 48842), (29, 59605, 57103), (30, 66036, 64143), (31, 9033, 7693)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 13443, 11623), (33, 19208, 16879), (34, 26306, 23500), (35, 34473, 31353), (36, 1269, 1024), (37, 43199, 40031), (38, 13445, 11633), (39, 2187, 1790)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 51812, 48855), (41, 19211, 16894), (42, 3640, 3021), (43, 59608, 57112), (44, 26310, 23519), (45, 5843, 4918), (46, 66038, 64148), (47, 34477, 31377)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 9038, 7709), (49, 34478, 31381), (50, 43204, 40050), (51, 51816, 48870), (52, 59611, 57123), (53, 5845, 4921), (54, 9040, 7713), (55, 13451, 11647)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 19216, 16907), (57, 26314, 23532), (58, 714, 570), (59, 34481, 31397), (60, 9042, 7723), (61, 1272, 1030), (62, 43207, 40063), (63, 13454, 11662)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 2191, 1799), (65, 51819, 48879), (66, 19220, 16926), (67, 3645, 3035), (68, 59613, 57128), (69, 26318, 23556), (70, 5850, 4937), (71, 13457, 11671)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 19223, 16934), (73, 26320, 23563), (74, 34486, 31421), (75, 43211, 40085), (76, 9047, 7736), (77, 13460, 11676), (78, 19226, 16941), (79, 26323, 23573)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 34489, 31432), (81, 5853, 4942), (82, 9050, 7741), (83, 13463, 11683), (84, 19229, 16951), (85, 26326, 23584), (86, 3650, 3042), (87, 5856, 4947)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 9053, 7748), (89, 13466, 11693), (90, 19232, 16962), (91, 51822, 48922), (92, 59615, 57162), (93, 66042, 64178), (94, 70840, 69566), (95, 43214, 40116)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 51825, 48927), (97, 59618, 57167), (98, 66045, 64182), (99, 34493, 31455), (100, 43217, 40121), (101, 51828, 48932), (102, 59621, 57171), (103, 26331, 23599)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 34496, 31460), (105, 43220, 40126), (106, 51831, 48936), (107, 2196, 1808), (108, 51832, 48960), (109, 43223, 40148), (110, 34500, 31480), (111, 26336, 23616)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 3653, 3048), (113, 59624, 57208), (114, 51835, 48971), (115, 43227, 40158), (116, 34505, 31490), (117, 5860, 4957), (118, 66048, 64226), (119, 59627, 57219)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 51839, 48981), (121, 43232, 40168), (122, 9059, 7764), (123, 70843, 69612), (124, 66051, 64237), (125, 59631, 57229), (126, 51844, 48991), (127, 13475, 11715)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab19 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab19 wordAt3) = true :=
  (all_append_true (sRow Parts.lab19 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab19 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab19 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab19 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab19 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab19 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab19 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab19 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab19 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab19 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab19 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab19 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab19 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab19 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab19 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab19.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab19.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab19, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S19
