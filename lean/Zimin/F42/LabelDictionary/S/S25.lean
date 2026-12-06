import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S25: the check (S) of the labels of ranks 3200 … 3327

The check (S) for the literal part `Parts.lab25`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S25
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 4036, 3808), (1, 805, 755), (2, 54269, 52877), (3, 28266, 27148), (4, 9901, 9412), (5, 20792, 19893), (6, 6440, 6104), (7, 36761, 35462)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 14652, 13973), (9, 28270, 27164), (10, 9904, 9419), (11, 2442, 2304), (12, 28271, 27174), (13, 6443, 6112), (14, 54270, 52903), (15, 20797, 19916)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 4041, 3824), (17, 36764, 35489), (18, 9907, 9433), (19, 28274, 27188), (20, 6446, 6118), (21, 1428, 1346), (22, 28275, 27197), (23, 14659, 14005)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 20802, 19937), (25, 9911, 9445), (26, 54271, 52929), (27, 36766, 35515), (28, 20804, 19943), (29, 28279, 27212), (30, 14664, 14013), (31, 4045, 3833)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 28280, 27224), (33, 9915, 9454), (34, 20808, 19959), (35, 6452, 6133), (36, 36769, 35543), (37, 14668, 14028), (38, 54272, 52957), (39, 28283, 27240)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 9919, 9461), (41, 2448, 2316), (42, 442, 416), (43, 54273, 53042), (44, 28284, 27319), (45, 9920, 9495), (46, 45678, 44454), (47, 20813, 20038)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 6456, 6160), (49, 36774, 35657), (50, 14673, 14088), (51, 4051, 3855), (52, 28288, 27344), (53, 9924, 9506), (54, 2451, 2328), (55, 72202, 71521)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 54274, 53076), (57, 28289, 27354), (58, 67887, 66980), (59, 45681, 44487), (60, 20818, 20065), (61, 61853, 60768), (62, 36778, 35685), (63, 14677, 14106)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 54278, 53101), (65, 28293, 27365), (66, 9927, 9516), (67, 54279, 53110), (68, 45686, 44513), (69, 36782, 35702), (70, 28296, 27374), (71, 72203, 71560)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 67889, 67017), (73, 61856, 60798), (74, 54282, 53122), (75, 14680, 14114), (76, 4054, 3863), (77, 36784, 35721), (78, 28299, 27387), (79, 20827, 20088)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 14683, 14122), (81, 61857, 60836), (82, 54284, 53161), (83, 45691, 44557), (84, 36787, 35736), (85, 20829, 20093), (86, 6464, 6180), (87, 1434, 1360)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 20830, 20115), (89, 14687, 14142), (90, 9935, 9540), (91, 6467, 6191), (92, 45692, 44611), (93, 36790, 35785), (94, 28306, 27439), (95, 20835, 20128)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 2456, 2338), (97, 28307, 27452), (98, 20837, 20137), (99, 14694, 14159), (100, 9940, 9553), (101, 54285, 53250), (102, 45694, 44644), (103, 36793, 35816)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 28310, 27464), (105, 4061, 3879), (106, 812, 770), (107, 45695, 44670), (108, 28312, 27488), (109, 14697, 14180), (110, 36796, 35850), (111, 20843, 20170)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 9944, 9569), (113, 28315, 27502), (114, 14701, 14187), (115, 6475, 6212), (116, 20846, 20184), (117, 9948, 9576), (118, 4065, 3890), (119, 36797, 35886)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 28317, 27527), (121, 20849, 20197), (122, 14706, 14204), (123, 54286, 53329), (124, 45697, 44731), (125, 36800, 35900), (126, 28320, 27537), (127, 14708, 14207)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab25 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab25 wordAt3) = true :=
  (all_append_true (sRow Parts.lab25 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab25 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab25 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab25 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab25 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab25 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab25 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab25 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab25 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab25 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab25 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab25 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab25 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab25 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab25 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab25.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab25.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab25, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S25
