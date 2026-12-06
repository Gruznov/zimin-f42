import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S02: the check (S) of the labels of ranks 256 … 383

The check (S) for the literal part `Parts.lab02`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S02
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 7045, 7470), (1, 21965, 22930), (2, 46828, 48059), (3, 269, 295), (4, 1609, 1741), (5, 7046, 7504), (6, 21966, 23009), (7, 46829, 48144)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 10709, 11349), (9, 29538, 30764), (10, 4469, 4788), (11, 15659, 16508), (12, 7050, 7511), (13, 21969, 23025), (14, 2732, 2944), (15, 10713, 11364)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 21970, 23037), (17, 15663, 16524), (18, 29541, 30792), (19, 46830, 48172), (20, 7054, 7520), (21, 15665, 16530), (22, 10718, 11372), (23, 21974, 23052)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 919, 1001), (25, 4475, 4803), (26, 21975, 23061), (27, 7058, 7532), (28, 29543, 30818), (29, 2736, 2953), (30, 15670, 16551), (31, 46831, 48198)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 4478, 4809), (33, 21978, 23075), (34, 1615, 1753), (35, 7061, 7546), (36, 21979, 23085), (37, 10725, 11404), (38, 29546, 30845), (39, 4481, 4817)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 15675, 16574), (41, 7064, 7553), (42, 21983, 23101), (43, 46832, 48224), (44, 508, 558), (45, 2741, 2969), (46, 10729, 11446), (47, 29549, 30936)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 55236, 56582), (49, 15679, 16630), (50, 38035, 39539), (51, 7067, 7579), (52, 21986, 23175), (53, 10733, 11453), (54, 29552, 30952), (55, 4486, 4838)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 15683, 16645), (57, 29553, 30964), (58, 21990, 23191), (59, 38038, 39567), (60, 55237, 56610), (61, 10737, 11462), (62, 21992, 23197), (63, 15688, 16653)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 29557, 30979), (65, 1619, 1764), (66, 7073, 7594), (67, 29558, 30988), (68, 10741, 11474), (69, 38040, 39593), (70, 4490, 4847), (71, 21997, 23218)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 55238, 56636), (73, 7076, 7600), (74, 29561, 31002), (75, 2747, 2981), (76, 10744, 11488), (77, 29562, 31012), (78, 15695, 16685), (79, 38043, 39620)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 7079, 7608), (81, 22002, 23241), (82, 10747, 11495), (83, 29566, 31028), (84, 55239, 56662), (85, 925, 1014), (86, 4495, 4863), (87, 15699, 16727)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 38046, 39711), (89, 62577, 63825), (90, 22006, 23297), (91, 46842, 48506), (92, 10750, 11521), (93, 29569, 31102), (94, 15703, 16734), (95, 38049, 39727)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 7084, 7629), (97, 22010, 23312), (98, 38050, 39739), (99, 29573, 31118), (100, 46845, 48534), (101, 62578, 63853), (102, 15707, 16743), (103, 29575, 31124)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 22015, 23320), (105, 38054, 39754), (106, 2751, 2992), (107, 10756, 11536), (108, 38055, 39763), (109, 15711, 16755), (110, 46847, 48560), (111, 7088, 7638)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 29580, 31145), (113, 62579, 63879), (114, 10759, 11542), (115, 38058, 39777), (116, 4501, 4875), (117, 15714, 16769), (118, 38059, 39787), (119, 22022, 23352)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 46850, 48587), (121, 10762, 11550), (122, 29585, 31168), (123, 15717, 16776), (124, 38063, 39803), (125, 62580, 63905), (126, 1625, 1777), (127, 7093, 7654)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab02 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab02 wordAt3) = true :=
  (all_append_true (sRow Parts.lab02 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab02 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab02 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab02 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab02 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab02 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab02 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab02 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab02 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab02 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab02 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab02 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab02 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab02 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab02 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab02.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab02.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab02, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S02
