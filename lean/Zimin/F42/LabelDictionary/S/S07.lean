import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S07: the check (S) of the labels of ranks 896 … 1023

The check (S) for the literal part `Parts.lab07`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S07
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 23882, 26512), (1, 31772, 34694), (2, 594, 731), (3, 7892, 9153), (4, 11886, 13599), (5, 17205, 19397), (6, 23885, 26523), (7, 321, 399)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 17207, 19418), (9, 11890, 13618), (10, 7897, 9170), (11, 5054, 5942), (12, 3119, 3713), (13, 57442, 59812), (14, 49246, 52059), (15, 40454, 43470)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 31784, 34747), (17, 64401, 66192), (18, 57445, 59816), (19, 49249, 52064), (20, 40457, 43475), (21, 69728, 70943), (22, 64404, 66196), (23, 57448, 59821)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 49252, 52069), (25, 73384, 74102), (26, 69731, 70947), (27, 64407, 66201), (28, 57451, 59826), (29, 23897, 26566), (30, 17216, 19435), (31, 11896, 13631)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 7901, 9179), (33, 31789, 34754), (34, 23900, 26570), (35, 17219, 19440), (36, 11899, 13636), (37, 40461, 43481), (38, 31792, 34758), (39, 23903, 26575)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 17222, 19445), (41, 49255, 52074), (42, 40464, 43485), (43, 31795, 34763), (44, 23906, 26580), (45, 168, 212), (46, 11902, 13662), (47, 49257, 52110)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 57454, 59856), (49, 64410, 66224), (50, 69734, 70965), (51, 7906, 9201), (52, 40469, 43533), (53, 49262, 52120), (54, 57458, 59866), (55, 64413, 66235)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 5061, 5964), (57, 31802, 34817), (58, 40474, 43543), (59, 49266, 52130), (60, 57461, 59877), (61, 3124, 3729), (62, 23913, 26633), (63, 31807, 34827)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 40478, 43553), (65, 49269, 52141), (66, 1861, 2249), (67, 49270, 52165), (68, 40481, 43575), (69, 31811, 34847), (70, 23918, 26650), (71, 57464, 59914)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 49273, 52169), (73, 40484, 43580), (74, 31814, 34852), (75, 64416, 66279), (76, 57467, 59918), (77, 49276, 52174), (78, 40487, 43585), (79, 69737, 71011)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 64419, 66283), (81, 57470, 59923), (82, 49279, 52179), (83, 17235, 19505), (84, 11911, 13684), (85, 7912, 9217), (86, 5065, 5974), (87, 3127, 3735)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 23923, 26665), (89, 17238, 19516), (90, 11914, 13694), (91, 7915, 9224), (92, 5068, 5979), (93, 31818, 34875), (94, 23926, 26676), (95, 17241, 19526)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 11917, 13701), (97, 7918, 9229), (98, 40490, 43616), (99, 31821, 34886), (100, 23929, 26686), (101, 17244, 19533), (102, 11920, 13706), (103, 5071, 5984)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 23931, 26693), (105, 57472, 59957), (106, 3132, 3742), (107, 17247, 19541), (108, 49282, 52222), (109, 1866, 2258), (110, 11923, 13715), (111, 40494, 43638)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 1075, 1317), (113, 7923, 9242), (114, 31826, 34910), (115, 599, 743), (116, 23935, 26717), (117, 17251, 19560), (118, 11926, 13730), (119, 7925, 9252)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 5076, 6000), (121, 57474, 59962), (122, 49285, 52231), (123, 40497, 43651), (124, 31829, 34926), (125, 7927, 9256), (126, 31830, 34930), (127, 64423, 66313)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab07 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab07 wordAt3) = true :=
  (all_append_true (sRow Parts.lab07 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab07 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab07 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab07 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab07 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab07 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab07 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab07 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab07 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab07 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab07 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab07 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab07 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab07 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab07 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab07.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab07.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab07, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S07
