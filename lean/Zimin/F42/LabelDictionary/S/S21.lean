import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S21: the check (S) of the labels of ranks 2688 … 2815

The check (S) for the literal part `Parts.lab21`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S21
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 34697, 31971), (1, 43421, 40637), (2, 52017, 49405), (3, 3701, 3163), (4, 9151, 7987), (5, 13596, 12012), (6, 19393, 17363), (7, 26518, 24072)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 731, 608), (9, 26519, 24083), (10, 9153, 7998), (11, 2231, 1891), (12, 34701, 31986), (13, 13599, 12031), (14, 3704, 3173), (15, 43424, 40646)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 19397, 17388), (17, 5931, 5134), (18, 52019, 49410), (19, 26523, 24100), (20, 9157, 8010), (21, 26525, 24105), (22, 34706, 32004), (23, 43428, 40658)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 52022, 49416), (25, 19401, 17399), (26, 26528, 24110), (27, 34709, 32009), (28, 43431, 40662), (29, 13605, 12046), (30, 19404, 17404), (31, 26531, 24115)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 34712, 32013), (33, 9161, 8016), (34, 13608, 12051), (35, 19407, 17409), (36, 26534, 24119), (37, 52024, 49419), (38, 59785, 57567), (39, 66173, 64477)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 70933, 69767), (41, 43434, 40667), (42, 52027, 49424), (43, 59788, 57572), (44, 66176, 64481), (45, 34716, 32019), (46, 43437, 40672), (47, 52030, 49429)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 59791, 57576), (49, 26538, 24125), (50, 34719, 32024), (51, 43440, 40677), (52, 52033, 49433), (53, 2235, 1898), (54, 5938, 5145), (55, 9166, 8027)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 13615, 12066), (57, 19417, 17428), (58, 399, 331), (59, 19418, 17451), (60, 34730, 32076), (61, 43453, 40728), (62, 52044, 49477), (63, 59800, 57612)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 13618, 12087), (65, 26549, 24177), (66, 34733, 32085), (67, 43456, 40740), (68, 52047, 49491), (69, 9170, 8046), (70, 19422, 17461), (71, 26552, 24186)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 34736, 32097), (73, 43459, 40754), (74, 5942, 5162), (75, 13622, 12097), (76, 19425, 17470), (77, 26555, 24198), (78, 34739, 32111), (79, 59802, 57640)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 66183, 64524), (81, 70937, 69791), (82, 74099, 73408), (83, 52050, 49516), (84, 59805, 57645), (85, 66186, 64529), (86, 70940, 69795), (87, 43463, 40771)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 52053, 49521), (89, 59808, 57650), (90, 66189, 64533), (91, 34743, 32117), (92, 43466, 40776), (93, 52056, 49526), (94, 59811, 57654), (95, 3713, 3195)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 59812, 57682), (97, 52059, 49552), (98, 43470, 40799), (99, 34747, 32137), (100, 9175, 8058), (101, 66192, 64573), (102, 59816, 57696), (103, 52064, 49566)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 43475, 40811), (105, 13627, 12111), (106, 70943, 69837), (107, 66196, 64587), (108, 59821, 57710), (109, 52069, 49578), (110, 19432, 17491), (111, 74102, 73445)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 70947, 69851), (113, 66201, 64601), (114, 59826, 57722), (115, 26565, 24229), (116, 734, 615), (117, 26566, 24259), (118, 19435, 17516), (119, 13631, 12132)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 9179, 8076), (121, 1304, 1104), (122, 34754, 32201), (123, 26570, 24273), (124, 19440, 17530), (125, 13636, 12144), (126, 2240, 1915), (127, 43481, 40883)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab21 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab21 wordAt3) = true :=
  (all_append_true (sRow Parts.lab21 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab21 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab21 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab21 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab21 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab21 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab21 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab21 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab21 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab21 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab21 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab21 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab21 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab21 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab21 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab21.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab21.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab21, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S21
