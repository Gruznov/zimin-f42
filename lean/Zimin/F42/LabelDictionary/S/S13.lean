import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S13: the check (S) of the labels of ranks 1664 … 1791

The check (S) for the literal part `Parts.lab13`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S13
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 32426, 36586), (1, 12261, 14540), (2, 49850, 54109), (3, 24471, 28111), (4, 8171, 9822), (5, 41108, 45500), (6, 17689, 20659), (7, 5248, 6386)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 32429, 36597), (9, 12265, 14547), (10, 3252, 4005), (11, 32430, 36602), (12, 24475, 28123), (13, 17693, 20668), (14, 12268, 14553), (15, 57943, 61722)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 49852, 54122), (17, 41111, 45513), (18, 32433, 36607), (19, 8177, 9832), (20, 1945, 2423), (21, 64770, 67791), (22, 41113, 45527), (23, 17696, 20681)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 57945, 61734), (25, 32436, 36623), (26, 12272, 14565), (27, 49855, 54141), (28, 24481, 28143), (29, 8181, 9841), (30, 41116, 45538), (31, 17700, 20688)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 5255, 6400), (33, 41117, 45543), (34, 32440, 36635), (35, 24485, 28152), (36, 17703, 20694), (37, 64771, 67803), (38, 57947, 61747), (39, 49858, 54154)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 41120, 45548), (41, 12278, 14575), (42, 3257, 4014), (43, 69969, 72150), (44, 49860, 54168), (45, 24488, 28165), (46, 64773, 67815), (47, 41123, 45564)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 17707, 20706), (49, 57950, 61766), (50, 32446, 36655), (51, 12282, 14584), (52, 49863, 54179), (53, 24492, 28172), (54, 8188, 9855), (55, 49864, 54184)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 41127, 45576), (57, 32450, 36664), (58, 24495, 28178), (59, 69970, 72162), (60, 64775, 67828), (61, 57953, 61779), (62, 49867, 54189), (63, 17713, 20716)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 5260, 6409), (65, 73519, 74919), (66, 57955, 61793), (67, 32453, 36677), (68, 69972, 72174), (69, 49870, 54205), (70, 24499, 28190), (71, 64778, 67847)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 41133, 45596), (73, 17717, 20725), (74, 57958, 61804), (75, 32457, 36684), (76, 12289, 14598), (77, 57959, 61809), (78, 49874, 54217), (79, 41137, 45605)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 32460, 36690), (81, 73520, 74931), (82, 69974, 72187), (83, 64781, 67860), (84, 57962, 61814), (85, 24505, 28200), (86, 8193, 9864), (87, 8772, 7101)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 25744, 22049), (89, 59123, 55271), (90, 65680, 62601), (91, 70603, 68390), (92, 73907, 72496), (93, 33847, 29617), (94, 42564, 38096), (95, 51227, 46884)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 59126, 55276), (97, 13088, 10779), (98, 33850, 29623), (99, 59127, 55281), (100, 18750, 15742), (101, 42568, 38105), (102, 65683, 62614), (103, 25750, 22059)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 51231, 46896), (105, 70605, 68403), (106, 33854, 29630), (107, 59130, 55292), (108, 73908, 72508), (109, 5661, 4512), (110, 18754, 15751), (111, 51234, 46912)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 59132, 55306), (113, 65686, 62633), (114, 70607, 68415), (115, 25754, 22071), (116, 33857, 29643), (117, 42574, 38125), (118, 51237, 46917), (119, 8777, 7110)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 25757, 22077), (121, 51238, 46922), (122, 13095, 10793), (123, 33861, 29652), (124, 59135, 55319), (125, 18760, 15761), (126, 42578, 38137), (127, 65688, 62646)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab13 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab13 wordAt3) = true :=
  (all_append_true (sRow Parts.lab13 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab13 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab13 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab13 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab13 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab13 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab13 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab13 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab13 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab13 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab13 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab13 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab13 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab13 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab13 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab13.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab13.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab13, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S13
