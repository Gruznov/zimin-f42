import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S10: the check (S) of the labels of ranks 1280 … 1407

The check (S) for the literal part `Parts.lab10`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S10
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 57561, 60596), (1, 5118, 6103), (2, 1886, 2303), (3, 12010, 13978), (4, 17361, 19907), (5, 24070, 27171), (6, 31976, 35476), (7, 5121, 6111)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 3166, 3823), (9, 24076, 27180), (10, 31979, 35486), (11, 40641, 44294), (12, 49406, 52909), (13, 1089, 1345), (14, 12020, 13999), (15, 17372, 19931)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 24080, 27195), (17, 31982, 35500), (18, 329, 415), (19, 31983, 35561), (20, 17376, 19979), (21, 24084, 27253), (22, 12026, 14041), (23, 5127, 6142)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 31984, 35572), (25, 12028, 14046), (26, 24086, 27264), (27, 8001, 9474), (28, 3171, 3845), (29, 40643, 44383), (30, 24088, 27273), (31, 31987, 35585)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 17383, 20000), (33, 8003, 9480), (34, 40644, 44394), (35, 17385, 20005), (36, 31989, 35596), (37, 12034, 14061), (38, 5132, 6152), (39, 49407, 53000)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 31991, 35605), (41, 40647, 44407), (42, 24095, 27294), (43, 12036, 14067), (44, 49408, 53011), (45, 24097, 27299), (46, 40649, 44418), (47, 17391, 20020)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 8008, 9490), (49, 57562, 60700), (50, 40651, 44427), (51, 49411, 53024), (52, 31998, 35626), (53, 17393, 20026), (54, 57563, 60711), (55, 32000, 35631)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 49413, 53035), (57, 24103, 27314), (58, 12041, 14077), (59, 8011, 9494), (60, 32002, 35642), (61, 40656, 44450), (62, 49414, 53049), (63, 57564, 60729)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 5137, 6159), (65, 24108, 27329), (66, 32007, 35653), (67, 40660, 44461), (68, 49417, 53059), (69, 3178, 3854), (70, 17402, 20048), (71, 24113, 27340)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 32011, 35664), (73, 40663, 44471), (74, 1896, 2327), (75, 12049, 14098), (76, 17407, 20059), (77, 24117, 27351), (78, 32014, 35674), (79, 24120, 27353)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 57565, 60753), (81, 64475, 66976), (82, 69765, 71528), (83, 73397, 74496), (84, 17412, 20064), (85, 49422, 53086), (86, 57570, 60764), (87, 64479, 66987)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 69768, 71538), (89, 12056, 14105), (90, 40670, 44497), (91, 49427, 53097), (92, 57574, 60775), (93, 64482, 66997), (94, 8021, 9515), (95, 32022, 35695)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 40675, 44508), (97, 49431, 53108), (98, 57577, 60785), (99, 3181, 3862), (100, 57578, 60810), (101, 49435, 53131), (102, 40681, 44529), (103, 32029, 35714)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 64483, 67034), (105, 57580, 60813), (106, 49438, 53135), (107, 40684, 44534), (108, 69769, 71579), (109, 64485, 67037), (110, 57583, 60817), (111, 49441, 53140)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 73398, 74536), (113, 69771, 71582), (114, 64488, 67041), (115, 57586, 60822), (116, 1095, 1359), (117, 40688, 44573), (118, 32035, 35748), (119, 24135, 27406)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 17422, 20101), (121, 8025, 9531), (122, 49444, 53192), (123, 40690, 44583), (124, 32038, 35758), (125, 24138, 27415), (126, 12064, 14135), (127, 57587, 60880)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab10 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab10 wordAt3) = true :=
  (all_append_true (sRow Parts.lab10 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab10 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab10 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab10 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab10 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab10 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab10 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab10 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab10 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab10 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab10 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab10 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab10 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab10 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab10 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab10.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab10.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab10, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S10
