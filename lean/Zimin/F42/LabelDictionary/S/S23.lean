import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S23: the check (S) of the labels of ranks 2944 … 3071

The check (S) for the literal part `Parts.lab23`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S23
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 13754, 12499), (1, 9272, 8354), (2, 66318, 64895), (3, 59982, 58142), (4, 52259, 50116), (5, 43686, 41425), (6, 13757, 12504), (7, 2270, 1998)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 215, 184), (9, 66321, 64934), (10, 34962, 32839), (11, 71030, 70064), (12, 43689, 41494), (13, 13758, 12551), (14, 66323, 64944), (15, 43690, 41500)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 71032, 70072), (17, 52265, 50187), (18, 19594, 18041), (19, 59989, 58213), (20, 26757, 24875), (21, 66327, 64957), (22, 34966, 32853), (23, 9275, 8394)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 59991, 58223), (25, 34967, 32859), (26, 66329, 64965), (27, 43695, 41519), (28, 13761, 12557), (29, 52270, 50216), (30, 19597, 18051), (31, 59995, 58236)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 26761, 24889), (33, 6017, 5406), (34, 52272, 50226), (35, 26762, 24895), (36, 59997, 58244), (37, 34972, 32878), (38, 9278, 8400), (39, 43700, 41548)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 13764, 12567), (41, 52276, 50239), (42, 19601, 18065), (43, 3765, 3358), (44, 43702, 41558), (45, 19602, 18071), (46, 52278, 50247), (47, 26767, 24914)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 6020, 5412), (49, 43705, 41569), (50, 34978, 32908), (51, 26770, 24924), (52, 19607, 18082), (53, 66333, 64996), (54, 60002, 58269), (55, 52283, 50262)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 43710, 41578), (57, 9283, 8413), (58, 13771, 12585), (59, 2273, 2014), (60, 43714, 41598), (61, 34986, 32935), (62, 26777, 24947), (63, 19612, 18100)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 13774, 12596), (65, 71037, 70118), (66, 66338, 65017), (67, 60010, 58297), (68, 52294, 50296), (69, 19615, 18105), (70, 3768, 3365), (71, 407, 354)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 71040, 70157), (73, 43722, 41681), (74, 74158, 73622), (75, 52297, 50365), (76, 19616, 18152), (77, 71042, 70167), (78, 52298, 50371), (79, 74160, 73630)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 60016, 58368), (81, 26783, 25015), (82, 66345, 65088), (83, 34994, 33018), (84, 71046, 70180), (85, 43726, 41695), (86, 13777, 12636), (87, 66347, 65098)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 43727, 41701), (89, 71048, 70188), (90, 52303, 50390), (91, 19619, 18158), (92, 60021, 58397), (93, 26786, 25025), (94, 66351, 65111), (95, 34998, 33032)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 9289, 8451), (97, 60023, 58407), (98, 34999, 33038), (99, 66353, 65119), (100, 43732, 41720), (101, 13780, 12642), (102, 52308, 50419), (103, 19622, 18168)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 60027, 58420), (105, 26790, 25039), (106, 6026, 5443), (107, 52310, 50429), (108, 26791, 25045), (109, 60029, 58428), (110, 35004, 33057), (111, 9292, 8457)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 52313, 50440), (113, 43738, 41750), (114, 35007, 33067), (115, 26796, 25056), (116, 71052, 70219), (117, 66358, 65144), (118, 60034, 58443), (119, 52318, 50449)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 13785, 12655), (121, 19629, 18186), (122, 3771, 3381), (123, 52322, 50469), (124, 43746, 41777), (125, 35014, 33090), (126, 26801, 25074), (127, 19632, 18197)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab23 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab23 wordAt3) = true :=
  (all_append_true (sRow Parts.lab23 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab23 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab23 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab23 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab23 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab23 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab23 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab23 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab23 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab23 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab23 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab23 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab23 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab23 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab23 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab23.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab23.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab23, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S23
