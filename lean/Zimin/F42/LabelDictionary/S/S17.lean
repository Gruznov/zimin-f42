import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S17: the check (S) of the labels of ranks 2176 … 2303

The check (S) for the literal part `Parts.lab17`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S17
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 26152, 22950), (1, 51693, 48090), (2, 13341, 11310), (3, 26154, 22955), (4, 43054, 39294), (5, 34316, 30702), (6, 51694, 48101), (7, 5789, 4769)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 13343, 11316), (9, 34318, 30711), (10, 19082, 16462), (11, 43057, 39307), (12, 8962, 7485), (13, 19084, 16467), (14, 34320, 30722), (15, 26161, 22976)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 43058, 39318), (17, 3606, 2932), (18, 8964, 7491), (19, 26163, 22985), (20, 13349, 11331), (21, 34323, 30735), (22, 5794, 4779), (23, 13351, 11336)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 26165, 22996), (25, 19091, 16488), (26, 34324, 30746), (27, 382, 296), (28, 34325, 30807), (29, 26169, 23054), (30, 19095, 16536), (31, 13357, 11378)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 1258, 1002), (33, 51695, 48192), (34, 43060, 39407), (35, 34328, 30821), (36, 26173, 23069), (37, 3611, 2954), (38, 5800, 4810), (39, 34331, 30831)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 26179, 23078), (41, 19106, 16560), (42, 13367, 11399), (43, 2171, 1754), (44, 5803, 4818), (45, 59524, 56489), (46, 51698, 48217), (47, 43066, 39438)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 34338, 30854), (49, 8981, 7554), (50, 19112, 16581), (51, 34339, 30862), (52, 59525, 56504), (53, 43068, 39451), (54, 65987, 63617), (55, 26189, 23108)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 43070, 39456), (57, 59527, 56515), (58, 51703, 48241), (59, 65988, 63628), (60, 13373, 11417), (61, 26191, 23114), (62, 51705, 48250), (63, 34345, 30877)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 59530, 56528), (65, 19117, 16591), (66, 34347, 30882), (67, 51707, 48261), (68, 43077, 39477), (69, 59531, 56539), (70, 8985, 7560), (71, 19119, 16597)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 43079, 39486), (73, 26197, 23129), (74, 51710, 48274), (75, 13378, 11427), (76, 26199, 23134), (77, 43081, 39497), (78, 34354, 30903), (79, 51711, 48285)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 5809, 4826), (81, 13380, 11433), (82, 34356, 30912), (83, 19125, 16612), (84, 43084, 39510), (85, 8990, 7570), (86, 19127, 16617), (87, 34358, 30923)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 26206, 23155), (89, 43085, 39521), (90, 707, 559), (91, 43086, 39582), (92, 34362, 30981), (93, 26210, 23203), (94, 19133, 16659), (95, 2175, 1765)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 59532, 56630), (97, 51713, 48374), (98, 43089, 39596), (99, 34366, 30996), (100, 5814, 4848), (101, 8996, 7601), (102, 43092, 39606), (103, 34372, 31005)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 26221, 23227), (105, 19143, 16680), (106, 3623, 2982), (107, 8999, 7609), (108, 65989, 63732), (109, 59535, 56655), (110, 51719, 48405), (111, 43099, 39629)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 13397, 11496), (113, 26227, 23248), (114, 43100, 39637), (115, 65990, 63747), (116, 51721, 48418), (117, 70813, 69229), (118, 34382, 31035), (119, 51723, 48423)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 65992, 63758), (121, 59540, 56679), (122, 70814, 69240), (123, 19149, 16698), (124, 34384, 31041), (125, 59542, 56688), (126, 43106, 39652), (127, 65995, 63771)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab17 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab17 wordAt3) = true :=
  (all_append_true (sRow Parts.lab17 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab17 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab17 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab17 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab17 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab17 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab17 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab17 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab17 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab17 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab17 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab17 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab17 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab17 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab17 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab17.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab17.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab17, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S17
