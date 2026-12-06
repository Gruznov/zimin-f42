import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S14: the check (S) of the labels of ranks 1792 … 1919

The check (S) for the literal part `Parts.lab14`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S14
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 25761, 22084), (1, 51241, 46933), (2, 70608, 68427), (3, 3520, 2763), (4, 13099, 10802), (5, 42581, 38153), (6, 51243, 46947), (7, 59138, 55338)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 65690, 62658), (9, 18764, 15773), (10, 25764, 22097), (11, 33867, 29672), (12, 42584, 38158), (13, 5666, 4521), (14, 18767, 15779), (15, 42585, 38163)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 8784, 7124), (17, 25768, 22106), (18, 51246, 46960), (19, 13105, 10812), (20, 33871, 29684), (21, 59140, 55351), (22, 18771, 15786), (23, 42588, 38174)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 65691, 62670), (25, 2112, 1634), (26, 8788, 7133), (27, 33874, 29700), (28, 42590, 38188), (29, 51249, 46979), (30, 59142, 55363), (31, 13109, 10824)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 18774, 15799), (33, 25774, 22126), (34, 33877, 29705), (35, 3525, 2772), (36, 13112, 10830), (37, 33878, 29710), (38, 5673, 4535), (39, 18778, 15808)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 42593, 38201), (41, 8794, 7143), (42, 25778, 22138), (43, 51251, 46992), (44, 13116, 10837), (45, 33881, 29721), (46, 59143, 55375), (47, 686, 518)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 1228, 942), (49, 18855, 15948), (50, 25881, 22312), (51, 34007, 29928), (52, 42739, 38441), (53, 51402, 47238), (54, 13171, 10939), (55, 18858, 15953)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 25884, 22319), (57, 34010, 29936), (58, 42741, 38450), (59, 8837, 7219), (60, 13174, 10944), (61, 18861, 15960), (62, 25887, 22327), (63, 34012, 29945)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 5706, 4593), (65, 8840, 7224), (66, 13177, 10951), (67, 18864, 15968), (68, 25889, 22336), (69, 374, 281), (70, 51403, 47294), (71, 59285, 55659)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 65812, 62928), (73, 70699, 68634), (74, 42744, 38503), (75, 51406, 47299), (76, 59288, 55663), (77, 65814, 62931), (78, 34016, 29990), (79, 42747, 38508)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 51409, 47303), (81, 59290, 55666), (82, 25894, 22369), (83, 34019, 29995), (84, 42750, 38512), (85, 51411, 47306), (86, 2129, 1669), (87, 51412, 47328)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 42753, 38532), (89, 34024, 30013), (90, 25900, 22385), (91, 3552, 2825), (92, 59291, 55698), (93, 51414, 47336), (94, 42756, 38541), (95, 34028, 30022)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 5712, 4613), (97, 65815, 62970), (98, 59293, 55706), (99, 51417, 47345), (100, 42760, 38550), (101, 8849, 7253), (102, 70700, 68677), (103, 65817, 62978)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 59296, 55715), (105, 51421, 47354), (106, 13190, 10991), (107, 34036, 30037), (108, 42765, 38561), (109, 51422, 47359), (110, 59297, 55722), (111, 25912, 22407)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 34039, 30042), (113, 42768, 38565), (114, 51424, 47362), (115, 18884, 16026), (116, 25915, 22412), (117, 34042, 30046), (118, 42770, 38568), (119, 13195, 10998)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 18887, 16031), (121, 25918, 22416), (122, 34044, 30049), (123, 692, 530), (124, 59298, 55745), (125, 65818, 63004), (126, 70701, 68697), (127, 73967, 72705)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab14 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab14 wordAt3) = true :=
  (all_append_true (sRow Parts.lab14 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab14 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab14 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab14 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab14 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab14 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab14 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab14 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab14 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab14 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab14 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab14 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab14 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab14 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab14 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab14.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab14.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab14, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S14
