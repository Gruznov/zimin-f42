import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S03: the check (S) of the labels of ranks 384 … 511

The check (S) for the literal part `Parts.lab03`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S03
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 22026, 23394), (1, 46853, 48678), (2, 68376, 69437), (3, 29589, 31224), (4, 55249, 56944), (5, 15720, 16802), (6, 38066, 39877), (7, 22030, 23401)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 46856, 48694), (9, 10767, 11571), (10, 29593, 31239), (11, 46857, 48706), (12, 38070, 39893), (13, 55252, 56972), (14, 68377, 69465), (15, 22034, 23410)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 38072, 39899), (17, 29598, 31247), (18, 46861, 48721), (19, 4505, 4886), (20, 15726, 16817), (21, 46862, 48730), (22, 22038, 23422), (23, 55254, 56998)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 10771, 11580), (25, 38077, 39920), (26, 68378, 69491), (27, 15729, 16823), (28, 46865, 48744), (29, 7099, 7666), (30, 22041, 23436), (31, 46866, 48754)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 29605, 31279), (33, 55257, 57025), (34, 15732, 16831), (35, 38082, 39943), (36, 22044, 23443), (37, 46870, 48770), (38, 68379, 69517), (39, 565, 657)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 4892, 5471), (41, 23445, 25170), (42, 57040, 58608), (43, 64095, 65289), (44, 69520, 70337), (45, 73262, 73751), (46, 16835, 18270), (47, 23448, 25175)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 31293, 33217), (49, 39955, 41924), (50, 48779, 50632), (51, 3006, 3396), (52, 16838, 18281), (53, 11592, 12722), (54, 48783, 50652), (55, 57051, 58642)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 64103, 65317), (57, 69525, 70358), (58, 23453, 25193), (59, 31300, 33240), (60, 39963, 41951), (61, 48788, 50661), (62, 7673, 8508), (63, 31303, 33250)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 57056, 58657), (65, 23458, 25204), (66, 48791, 50672), (67, 4895, 5478), (68, 23459, 25210), (69, 57058, 58665), (70, 16845, 18299), (71, 48793, 50682)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 11597, 12735), (73, 39969, 41981), (74, 64108, 65342), (75, 31308, 33269), (76, 57062, 58678), (77, 7676, 8514), (78, 31309, 33275), (79, 64110, 65350)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 23463, 25224), (81, 57064, 58688), (82, 16848, 18309), (83, 48798, 50711), (84, 69529, 70389), (85, 39974, 42000), (86, 64114, 65363), (87, 11600, 12741)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 39975, 42006), (89, 69531, 70397), (90, 31313, 33289), (91, 64116, 65373), (92, 23466, 25234), (93, 57069, 58717), (94, 73267, 73797), (95, 48803, 50730)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 69535, 70410), (97, 16851, 18315), (98, 48804, 50736), (99, 73269, 73805), (100, 39979, 42020), (101, 69537, 70420), (102, 304, 357), (103, 3009, 3412)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 16852, 18362), (105, 48807, 50805), (106, 57075, 58788), (107, 64123, 65444), (108, 69540, 70459), (109, 11603, 12781), (110, 16855, 18367), (111, 23472, 25302)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 31321, 33372), (113, 39987, 42103), (114, 1784, 2043), (115, 11606, 12792), (116, 7682, 8552), (117, 39991, 42123), (118, 48818, 50839), (119, 57083, 58816)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 64128, 65465), (121, 16860, 18385), (122, 23479, 25325), (123, 31329, 33399), (124, 39996, 42132), (125, 4901, 5509), (126, 23482, 25335), (127, 48823, 50854)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab03 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab03 wordAt3) = true :=
  (all_append_true (sRow Parts.lab03 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab03 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab03 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab03 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab03 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab03 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab03 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab03 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab03 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab03 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab03 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab03 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab03 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab03 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab03 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab03.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab03.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab03, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S03
