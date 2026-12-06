import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S06: the check (S) of the labels of ranks 768 … 895

The check (S) for the literal part `Parts.lab06`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S06
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 31591, 34288), (1, 64285, 65980), (2, 57297, 59513), (3, 49074, 51677), (4, 40267, 43034), (5, 69644, 70810), (6, 64288, 65984), (7, 57300, 59518)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 49077, 51682), (9, 23715, 26130), (10, 17060, 19058), (11, 11769, 13326), (12, 7804, 8949), (13, 31595, 34294), (14, 23718, 26134), (15, 17063, 19063)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 11772, 13331), (17, 40270, 43039), (18, 31598, 34298), (19, 23721, 26139), (20, 17066, 19068), (21, 49079, 51685), (22, 40273, 43043), (23, 31601, 34303)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 23724, 26144), (25, 7808, 8955), (26, 23726, 26149), (27, 49082, 51691), (28, 4990, 5787), (29, 17070, 19079), (30, 40277, 43055), (31, 3073, 3604)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 11778, 13346), (33, 31606, 34321), (34, 1826, 2166), (35, 7812, 8967), (36, 23730, 26166), (37, 582, 705), (38, 23731, 26177), (39, 17074, 19104)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 11781, 13365), (41, 7814, 8978), (42, 3076, 3614), (43, 49084, 51696), (44, 40280, 43064), (45, 31610, 34336), (46, 23734, 26185), (47, 11784, 13371)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 31613, 34342), (49, 57306, 59528), (50, 7817, 8983), (51, 23737, 26194), (52, 49088, 51708), (53, 4996, 5807), (54, 17080, 19122), (55, 40285, 43082)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 3078, 3618), (57, 11788, 13383), (58, 31617, 34359), (59, 1050, 1262), (60, 31618, 34370), (61, 23741, 26219), (62, 17083, 19141), (63, 11790, 13394)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 4999, 5817), (65, 57308, 59533), (66, 49091, 51717), (67, 40289, 43097), (68, 31621, 34378), (69, 17086, 19147), (70, 40292, 43103), (71, 64293, 65993)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 11793, 13399), (73, 31624, 34387), (74, 57312, 59545), (75, 7823, 9003), (76, 23747, 26237), (77, 49096, 51735), (78, 5001, 5821), (79, 17090, 19159)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 40296, 43120), (81, 1831, 2179), (82, 40297, 43131), (83, 31628, 34412), (84, 23750, 26256), (85, 17092, 19170), (86, 7826, 9013), (87, 64295, 65998)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 57315, 59554), (89, 49100, 51750), (90, 40300, 43139), (91, 23753, 26262), (92, 49103, 51756), (93, 69649, 70819), (94, 17095, 19175), (95, 40303, 43148)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 64299, 66010), (97, 11799, 13419), (98, 31634, 34430), (99, 57320, 59572), (100, 7828, 9017), (101, 23757, 26274), (102, 49107, 51773), (103, 3083, 3631)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 49108, 51784), (105, 40307, 43173), (106, 31637, 34449), (107, 23759, 26285), (108, 11802, 13429), (109, 69651, 70824), (110, 64302, 66019), (111, 57324, 59587)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 49111, 51792), (113, 165, 205), (114, 84, 105), (115, 3113, 3694), (116, 23873, 26492), (117, 31765, 34673), (118, 40438, 43398), (119, 49234, 51998)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 1854, 2226), (121, 17196, 19377), (122, 23878, 26502), (123, 31769, 34683), (124, 40441, 43409), (125, 1067, 1297), (126, 11881, 13589), (127, 17201, 19387)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab06 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab06 wordAt3) = true :=
  (all_append_true (sRow Parts.lab06 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab06 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab06 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab06 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab06 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab06 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab06 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab06 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab06 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab06 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab06 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab06 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab06 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab06 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab06 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab06.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab06.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab06, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S06
