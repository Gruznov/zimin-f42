import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S22: the check (S) of the labels of ranks 2816 … 2943

The check (S) for the literal part `Parts.lab22`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S22
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 34758, 32215), (1, 26575, 24287), (2, 19445, 17542), (3, 3717, 3210), (4, 52074, 49647), (5, 43485, 40897), (6, 34763, 32229), (7, 26580, 24299)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 5950, 5191), (9, 212, 176), (10, 402, 339), (11, 52214, 49878), (12, 19536, 17722), (13, 59955, 57966), (14, 26692, 24509), (15, 5984, 5264)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 52216, 49888), (17, 26693, 24515), (18, 59957, 57974), (19, 34897, 32474), (20, 9234, 8198), (21, 43630, 41161), (22, 13710, 12300), (23, 52220, 49901)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 19540, 17736), (25, 3742, 3264), (26, 43632, 41171), (27, 19541, 17742), (28, 52222, 49909), (29, 26698, 24534), (30, 5987, 5270), (31, 34902, 32503)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 9237, 8208), (33, 43636, 41184), (34, 13714, 12314), (35, 2258, 1954), (36, 34904, 32513), (37, 13715, 12320), (38, 43638, 41192), (39, 19546, 17761)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 3745, 3270), (41, 26703, 24563), (42, 5990, 5280), (43, 34908, 32526), (44, 9241, 8222), (45, 1317, 1132), (46, 26705, 24573), (47, 9242, 8228)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 34910, 32534), (49, 13720, 12339), (50, 2261, 1960), (51, 26708, 24584), (52, 19552, 17791), (53, 13723, 12349), (54, 9247, 8239), (55, 52226, 49940)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 43643, 41217), (57, 34915, 32549), (58, 26713, 24593), (59, 3750, 3283), (60, 5997, 5298), (61, 743, 636), (62, 26717, 24613), (63, 19560, 17818)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 13730, 12372), (65, 9252, 8257), (66, 6000, 5309), (67, 59962, 58020), (68, 52231, 49961), (69, 43651, 41245), (70, 34926, 32583), (71, 9255, 8262)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 1320, 1139), (73, 109, 92), (74, 59965, 58059), (75, 26725, 24696), (76, 66311, 64841), (77, 34929, 32652), (78, 9256, 8309), (79, 59967, 58069)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 34930, 32658), (81, 66313, 64849), (82, 43657, 41316), (83, 13736, 12440), (84, 52238, 50032), (85, 19568, 17901), (86, 59971, 58082), (87, 26729, 24710)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 6003, 5349), (89, 52240, 50042), (90, 26730, 24716), (91, 59973, 58090), (92, 34935, 32677), (93, 9259, 8315), (94, 43662, 41345), (95, 13739, 12450)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 52244, 50055), (97, 19572, 17915), (98, 3756, 3321), (99, 43664, 41355), (100, 19573, 17921), (101, 52246, 50063), (102, 26735, 24735), (103, 6006, 5355)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 34940, 32706), (105, 9262, 8325), (106, 43668, 41368), (107, 13743, 12464), (108, 2267, 1991), (109, 34942, 32716), (110, 13744, 12470), (111, 43670, 41376)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 19578, 17940), (113, 3759, 3327), (114, 34945, 32727), (115, 26741, 24765), (116, 19581, 17950), (117, 13749, 12481), (118, 59977, 58121), (119, 52251, 50088)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 43675, 41391), (121, 34950, 32736), (122, 6011, 5368), (123, 9269, 8343), (124, 1323, 1155), (125, 34954, 32756), (126, 26749, 24792), (127, 19588, 17973)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab22 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab22 wordAt3) = true :=
  (all_append_true (sRow Parts.lab22 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab22 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab22 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab22 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab22 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab22 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab22 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab22 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab22 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab22 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab22 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab22 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab22 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab22 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab22 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab22.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab22.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab22, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S22
