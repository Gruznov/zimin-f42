import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S26: the check (S) of the labels of ranks 3328 … 3455

The check (S) for the literal part `Parts.lab26`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S26
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 6480, 6221), (1, 72204, 71683), (2, 61859, 61011), (3, 45699, 44753), (4, 67892, 67195), (5, 54290, 53361), (6, 36803, 35918), (7, 61862, 61025)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 45703, 44760), (9, 28324, 27551), (10, 54293, 53375), (11, 36807, 35925), (12, 20855, 20215), (13, 61863, 61049), (14, 54295, 53387), (15, 45708, 44776)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 36810, 35933), (17, 72205, 71737), (18, 67894, 67242), (19, 61866, 61060), (20, 54298, 53396), (21, 20858, 20219), (22, 9955, 9592), (23, 2462, 2351)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 28330, 27589), (25, 20860, 20240), (26, 14715, 14232), (27, 9958, 9603), (28, 45711, 44843), (29, 36813, 35986), (30, 28333, 27600), (31, 20863, 20249)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 4071, 3901), (33, 36815, 36002), (34, 28336, 27613), (35, 20867, 20259), (36, 14721, 14247), (37, 54299, 53493), (38, 45714, 44873), (39, 36819, 36013)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 28340, 27622), (41, 6488, 6238), (42, 1441, 1374), (43, 236, 224), (44, 61867, 61290), (45, 28341, 27765), (46, 6489, 6275), (47, 54301, 53668)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 20872, 20382), (49, 4075, 3929), (50, 45717, 45069), (51, 14725, 14340), (52, 2468, 2373), (53, 36823, 36206), (54, 9966, 9681), (55, 1444, 1386)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 20875, 20403), (57, 14728, 14354), (58, 9969, 9689), (59, 6495, 6292), (60, 54302, 53692), (61, 45719, 45090), (62, 36827, 36224), (63, 28349, 27807)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 4080, 3941), (65, 28350, 27815), (66, 20881, 20422), (67, 14734, 14369), (68, 9974, 9700), (69, 61868, 61344), (70, 54304, 53722), (71, 45722, 45120)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 36830, 36250), (73, 6499, 6300), (74, 818, 784), (75, 72206, 71894), (76, 45723, 45143), (77, 14736, 14387), (78, 67896, 67485), (79, 36832, 36277)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 9977, 9713), (81, 61871, 61381), (82, 28355, 27856), (83, 6502, 6309), (84, 54308, 53767), (85, 20886, 20460), (86, 4085, 3953), (87, 45727, 45171)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 36836, 36298), (89, 28359, 27870), (90, 20889, 20468), (91, 72207, 71924), (92, 67898, 67513), (93, 61874, 61406), (94, 54311, 53787), (95, 14742, 14404)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 2475, 2389), (97, 20891, 20479), (98, 14744, 14411), (99, 9984, 9730), (100, 6507, 6321), (101, 54312, 53818), (102, 45731, 45216), (103, 36840, 36339)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 28363, 27903), (105, 20894, 20492), (106, 4089, 3961), (107, 449, 431), (108, 54313, 53871), (109, 28365, 27940), (110, 9987, 9753), (111, 45733, 45275)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 20897, 20526), (113, 6511, 6338), (114, 36843, 36400), (115, 14750, 14451), (116, 4093, 3973), (117, 28368, 27962), (118, 9991, 9763), (119, 2481, 2403)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 28369, 27971), (121, 20901, 20549), (122, 14754, 14466), (123, 9994, 9771), (124, 54314, 53912), (125, 45735, 45313), (126, 36846, 36431), (127, 28372, 27983)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab26 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab26 wordAt3) = true :=
  (all_append_true (sRow Parts.lab26 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab26 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab26 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab26 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab26 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab26 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab26 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab26 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab26 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab26 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab26 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab26 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab26 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab26 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab26 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab26.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab26.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab26, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S26
