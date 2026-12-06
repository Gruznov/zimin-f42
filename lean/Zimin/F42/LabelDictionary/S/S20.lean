import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S20: the check (S) of the labels of ranks 2560 … 2687

The check (S) for the literal part `Parts.lab20`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S20
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 205, 161), (1, 26343, 23669), (2, 34512, 31544), (3, 43237, 40216), (4, 51846, 49027), (5, 19245, 17022), (6, 26346, 23674), (7, 34515, 31549)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 43240, 40220), (9, 13478, 11741), (10, 19248, 17027), (11, 26349, 23679), (12, 34518, 31553), (13, 9064, 7786), (14, 13481, 11746), (15, 19251, 17032)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 26352, 23683), (17, 59634, 57259), (18, 66054, 64260), (19, 70846, 69630), (20, 74043, 73325), (21, 51849, 49032), (22, 59637, 57264), (23, 66057, 64265)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 70849, 69634), (25, 43244, 40226), (26, 51852, 49037), (27, 59640, 57269), (28, 66060, 64269), (29, 34523, 31560), (30, 43247, 40231), (31, 51855, 49042)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 59643, 57273), (33, 3658, 3064), (34, 5867, 4979), (35, 9068, 7795), (36, 13487, 11759), (37, 19260, 17049), (38, 390, 312), (39, 26364, 23726)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 19262, 17070), (41, 13491, 11778), (42, 9073, 7812), (43, 719, 582), (44, 34535, 31613), (45, 26367, 23737), (46, 19266, 17080), (47, 13496, 11788)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 1280, 1050), (49, 43260, 40292), (50, 34538, 31624), (51, 26371, 23747), (52, 19271, 17090), (53, 2203, 1831), (54, 51867, 49103), (55, 43263, 40303)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 34542, 31634), (57, 26376, 23757), (58, 3664, 3083), (59, 105, 84), (60, 208, 168), (61, 51990, 49309), (62, 59761, 57498), (63, 66159, 64442)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 70926, 69753), (65, 13575, 11948), (66, 26490, 23964), (67, 34670, 31858), (68, 43394, 40528), (69, 51993, 49317), (70, 3694, 3146), (71, 51994, 49328)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 26492, 23975), (73, 9137, 7948), (74, 59765, 57513), (75, 34673, 31877), (76, 13578, 11958), (77, 66162, 64451), (78, 43398, 40553), (79, 19372, 17292)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 70928, 69758), (81, 51998, 49345), (82, 26496, 23987), (83, 43401, 40562), (84, 52001, 49351), (85, 59770, 57531), (86, 66166, 64463), (87, 9139, 7952)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 19375, 17297), (89, 26499, 23993), (90, 34679, 31895), (91, 43404, 40570), (92, 2226, 1878), (93, 43405, 40581), (94, 19377, 17308), (95, 5920, 5100)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 52005, 49366), (97, 26502, 24012), (98, 9142, 7962), (99, 59773, 57540), (100, 34683, 31920), (101, 13584, 11978), (102, 66168, 64468), (103, 43409, 40598)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 19381, 17320), (105, 34686, 31929), (106, 43412, 40604), (107, 52010, 49384), (108, 59777, 57552), (109, 5922, 5104), (110, 13587, 11983), (111, 19384, 17326)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 26508, 24030), (113, 34689, 31937), (114, 1297, 1085), (115, 34690, 31948), (116, 13589, 11994), (117, 3699, 3159), (118, 43416, 40619), (119, 19387, 17345)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 5925, 5114), (121, 52013, 49393), (122, 26512, 24055), (123, 9148, 7982), (124, 59779, 57557), (125, 34694, 31965), (126, 13593, 12006), (127, 26515, 24064)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab20 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab20 wordAt3) = true :=
  (all_append_true (sRow Parts.lab20 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab20 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab20 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab20 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab20 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab20 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab20 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab20 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab20 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab20 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab20 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab20 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab20 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab20 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab20 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab20.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab20.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab20, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S20
