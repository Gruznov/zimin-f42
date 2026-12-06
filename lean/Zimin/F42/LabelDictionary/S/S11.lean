import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S11: the check (S) of the labels of ranks 1408 … 1535

The check (S) for the literal part `Parts.lab11`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S11
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 49446, 53202), (1, 40693, 44593), (2, 32041, 35767), (3, 17426, 20111), (4, 64489, 67102), (5, 57589, 60890), (6, 49449, 53212), (7, 40696, 44602)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 24142, 27425), (9, 17429, 20114), (10, 12069, 14141), (11, 8032, 9539), (12, 5150, 6190), (13, 1901, 2337), (14, 49456, 53231), (15, 40707, 44621)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 32056, 35793), (17, 24154, 27445), (18, 57593, 60909), (19, 49458, 53234), (20, 40710, 44625), (21, 32059, 35798), (22, 64491, 67118), (23, 57595, 60912)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 49461, 53238), (25, 40713, 44630), (26, 69772, 71645), (27, 64493, 67121), (28, 57598, 60916), (29, 49464, 53243), (30, 613, 769), (31, 32063, 35828)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 24160, 27473), (33, 17443, 20153), (34, 12079, 14171), (35, 40716, 44661), (36, 32065, 35831), (37, 24163, 27477), (38, 17446, 20158), (39, 49465, 53269)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 40718, 44664), (41, 32068, 35835), (42, 24166, 27482), (43, 57599, 60938), (44, 49467, 53272), (45, 40721, 44668), (46, 32071, 35840), (47, 1907, 2350)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 1102, 1373), (49, 49630, 53525), (50, 32192, 36042), (51, 17514, 20283), (52, 40870, 44910), (53, 24261, 27649), (54, 12130, 14265), (55, 32195, 36051)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 17518, 20290), (57, 8074, 9626), (58, 24264, 27658), (59, 12134, 14272), (60, 5179, 6249), (61, 32196, 36062), (62, 24266, 27665), (63, 17523, 20301)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 12137, 14278), (65, 49631, 53538), (66, 40872, 44925), (67, 32199, 36066), (68, 24269, 27670), (69, 5182, 6253), (70, 1913, 2363), (71, 57759, 61195)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 40874, 44939), (73, 24271, 27685), (74, 49634, 53552), (75, 32203, 36087), (76, 17528, 20320), (77, 40877, 44948), (78, 24275, 27692), (79, 12142, 14293)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 32206, 36096), (81, 17532, 20327), (82, 8083, 9646), (83, 40878, 44959), (84, 32208, 36103), (85, 24280, 27703), (86, 17535, 20333), (87, 57760, 61208)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 49636, 53567), (89, 40881, 44963), (90, 32211, 36108), (91, 8086, 9650), (92, 3208, 3921), (93, 64630, 67362), (94, 49638, 53581), (95, 32213, 36123)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 57763, 61222), (97, 40885, 44984), (98, 24285, 27722), (99, 49641, 53590), (100, 32217, 36130), (101, 17540, 20348), (102, 40888, 44993), (103, 24289, 27729)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 12151, 14313), (105, 49642, 53601), (106, 40890, 45000), (107, 32222, 36141), (108, 24292, 27735), (109, 64631, 67375), (110, 57765, 61237), (111, 49645, 53605)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 40893, 45005), (113, 12154, 14317), (114, 5189, 6270), (115, 69872, 71830), (116, 57767, 61251), (117, 40895, 45020), (118, 64634, 67389), (119, 49649, 53626)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 32227, 36160), (121, 57770, 61260), (122, 40899, 45027), (123, 24297, 27750), (124, 49652, 53635), (125, 32231, 36167), (126, 17549, 20368), (127, 57771, 61271)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab11 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab11 wordAt3) = true :=
  (all_append_true (sRow Parts.lab11 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab11 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab11 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab11 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab11 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab11 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab11 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab11 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab11 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab11 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab11 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab11 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab11 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab11 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab11 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab11.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab11.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab11, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S11
