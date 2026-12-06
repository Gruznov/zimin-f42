import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S12: the check (S) of the labels of ranks 1536 … 1663

The check (S) for the literal part `Parts.lab12`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S12
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 49654, 53642), (1, 40904, 45038), (2, 32234, 36173), (3, 69873, 71843), (4, 64636, 67404), (5, 57774, 61275), (6, 49657, 53647), (7, 17552, 20372)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 8093, 9667), (9, 5192, 6274), (10, 32236, 36186), (11, 40907, 45058), (12, 49658, 53666), (13, 57775, 61296), (14, 3213, 3928), (15, 24307, 27773)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 32240, 36195), (17, 40910, 45067), (18, 49660, 53674), (19, 1920, 2372), (20, 17560, 20390), (21, 24311, 27782), (22, 32243, 36204), (23, 40912, 45075)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 1109, 1385), (25, 12168, 14348), (26, 17564, 20399), (27, 24314, 27791), (28, 32245, 36212), (29, 17567, 20402), (30, 12173, 14353), (31, 8106, 9688)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 5201, 6291), (33, 3219, 3940), (34, 57779, 61328), (35, 49668, 53702), (36, 40924, 45098), (37, 32258, 36230), (38, 64638, 67450), (39, 57781, 61331)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 49671, 53706), (41, 40927, 45103), (42, 69874, 71877), (43, 64640, 67453), (44, 57784, 61335), (45, 49674, 53711), (46, 73460, 74722), (47, 69876, 71880)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 64643, 67457), (49, 57787, 61340), (50, 621, 783), (51, 32263, 36258), (52, 24331, 27833), (53, 17580, 20436), (54, 12182, 14379), (55, 40931, 45133)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 32265, 36261), (57, 24334, 27837), (58, 17583, 20441), (59, 49677, 53739), (60, 40933, 45136), (61, 32268, 36265), (62, 24337, 27842), (63, 57788, 61363)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 49679, 53742), (65, 40936, 45140), (66, 32271, 36270), (67, 12187, 14386), (68, 49680, 53747), (69, 57789, 61370), (70, 64644, 67483), (71, 69877, 71900)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 8116, 9712), (73, 40941, 45151), (74, 49684, 53756), (75, 57792, 61379), (76, 64646, 67491), (77, 5209, 6308), (78, 32279, 36285), (79, 40945, 45160)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 49687, 53765), (81, 57794, 61387), (82, 3225, 3952), (83, 24349, 27864), (84, 32283, 36294), (85, 40948, 45169), (86, 49689, 53773), (87, 1928, 2388)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 49690, 53795), (89, 40951, 45189), (90, 32288, 36312), (91, 24355, 27880), (92, 57795, 61419), (93, 49692, 53798), (94, 40954, 45193), (95, 32291, 36317)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 64647, 67530), (97, 57797, 61422), (98, 49695, 53802), (99, 40957, 45198), (100, 69878, 71943), (101, 64649, 67533), (102, 57800, 61426), (103, 49698, 53807)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 337, 430), (105, 24360, 27913), (106, 17603, 20499), (107, 12200, 14426), (108, 8125, 9741), (109, 5215, 6328), (110, 32295, 36362), (111, 24362, 27922)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 17606, 20507), (113, 12203, 14433), (114, 8128, 9746), (115, 40960, 45251), (116, 32297, 36371), (117, 24365, 27930), (118, 17609, 20514), (119, 12206, 14438)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 49699, 53863), (121, 40962, 45260), (122, 32300, 36379), (123, 24368, 27937), (124, 17612, 20519), (125, 1119, 1405), (126, 627, 795), (127, 57942, 61710)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab12 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab12 wordAt3) = true :=
  (all_append_true (sRow Parts.lab12 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab12 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab12 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab12 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab12 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab12 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab12 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab12 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab12 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab12 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab12 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab12 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab12 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab12 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab12 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab12.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab12.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab12, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S12
