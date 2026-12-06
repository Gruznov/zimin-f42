import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S04: the check (S) of the labels of ranks 512 … 639

The check (S) for the literal part `Parts.lab04`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S04
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 16865, 18396), (1, 39999, 42143), (2, 3012, 3419), (3, 16866, 18402), (4, 48825, 50862), (5, 11613, 12810), (6, 40001, 42153), (7, 7687, 8565)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 31335, 33429), (9, 57088, 58841), (10, 23487, 25354), (11, 48829, 50875), (12, 4904, 5515), (13, 23488, 25360), (14, 57090, 58849), (15, 16870, 18416)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 48831, 50885), (17, 11616, 12820), (18, 40006, 42182), (19, 64132, 65496), (20, 31340, 33448), (21, 57094, 58862), (22, 7690, 8571), (23, 31341, 33454)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 64134, 65504), (25, 23492, 25374), (26, 57096, 58872), (27, 16873, 18426), (28, 48836, 50914), (29, 69545, 70505), (30, 40011, 42201), (31, 64138, 65517)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 11619, 12826), (33, 40012, 42207), (34, 69547, 70513), (35, 31345, 33468), (36, 64140, 65527), (37, 158, 189), (38, 1787, 2059), (39, 11620, 12873)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 40015, 42276), (41, 48842, 50985), (42, 57103, 58943), (43, 64143, 65566), (44, 7693, 8611), (45, 11623, 12878), (46, 16879, 18494), (47, 23500, 25457)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 31353, 33551), (49, 1024, 1192), (50, 7696, 8622), (51, 4910, 5553), (52, 31357, 33571), (53, 40026, 42310), (54, 48850, 51013), (55, 57108, 58964)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 11628, 12896), (57, 16886, 18517), (58, 23508, 25484), (59, 31362, 33580), (60, 3018, 3450), (61, 16889, 18527), (62, 40031, 42325), (63, 11633, 12907)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 31365, 33591), (65, 1790, 2066), (66, 11634, 12913), (67, 40033, 42333), (68, 7703, 8640), (69, 31367, 33601), (70, 4915, 5566), (71, 23514, 25514)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 48855, 51038), (73, 16894, 18546), (74, 40037, 42346), (75, 3021, 3456), (76, 16895, 18552), (77, 48857, 51046), (78, 11638, 12927), (79, 40039, 42356)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 7706, 8650), (81, 31372, 33630), (82, 57112, 58995), (83, 23519, 25533), (84, 48861, 51059), (85, 4918, 5572), (86, 23520, 25539), (87, 57114, 59003)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 16899, 18566), (89, 48863, 51069), (90, 11641, 12937), (91, 40044, 42385), (92, 64148, 65612), (93, 31377, 33649), (94, 57118, 59016), (95, 7709, 8656)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 31378, 33655), (97, 64150, 65620), (98, 23524, 25553), (99, 57120, 59026), (100, 80, 97), (101, 1027, 1208), (102, 7710, 8703), (103, 31381, 33724)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 40050, 42456), (105, 48870, 51140), (106, 57123, 59065), (107, 4921, 5612), (108, 7713, 8708), (109, 11647, 13005), (110, 16907, 18649), (111, 23532, 25636)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 570, 677), (113, 4924, 5623), (114, 3027, 3494), (115, 23536, 25656), (116, 31392, 33758), (117, 40058, 42484), (118, 48875, 51161), (119, 7718, 8726)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 11654, 13028), (121, 16915, 18676), (122, 23541, 25665), (123, 1796, 2097), (124, 11657, 13038), (125, 31397, 33773), (126, 7723, 8737), (127, 23544, 25676)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab04 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab04 wordAt3) = true :=
  (all_append_true (sRow Parts.lab04 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab04 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab04 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab04 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab04 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab04 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab04 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab04 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab04 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab04 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab04 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab04 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab04 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab04 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab04 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab04.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab04.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab04, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S04
