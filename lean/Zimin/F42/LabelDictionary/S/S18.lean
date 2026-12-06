import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S18: the check (S) of the labels of ranks 2304 … 2431

The check (S) for the literal part `Parts.lab18`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S18
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 26232, 23258), (1, 43108, 39657), (2, 59544, 56699), (3, 51730, 48444), (4, 65996, 63782), (5, 13401, 11502), (6, 26234, 23264), (7, 51732, 48453)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 34390, 31056), (9, 59547, 56712), (10, 19154, 16708), (11, 34392, 31061), (12, 51734, 48464), (13, 43115, 39678), (14, 59548, 56723), (15, 9005, 7617)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 19156, 16714), (17, 43117, 39687), (18, 26240, 23279), (19, 51737, 48477), (20, 13406, 11512), (21, 26242, 23284), (22, 43119, 39698), (23, 34399, 31082)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 51738, 48488), (25, 1264, 1015), (26, 51739, 48549), (27, 43123, 39756), (28, 34403, 31130), (29, 26248, 23326), (30, 3627, 2993), (31, 65997, 63873)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 59550, 56812), (33, 51742, 48563), (34, 43127, 39771), (35, 9010, 7639), (36, 13412, 11543), (37, 51745, 48573), (38, 43133, 39780), (39, 34414, 31154)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 26258, 23347), (41, 5826, 4876), (42, 13415, 11551), (43, 70815, 69344), (44, 66000, 63898), (45, 59556, 56843), (46, 51752, 48596), (47, 19173, 16777)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 34420, 31175), (49, 51753, 48604), (50, 70816, 69359), (51, 59558, 56856), (52, 74031, 73136), (53, 43143, 39810), (54, 59560, 56861), (55, 70818, 69370)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 66005, 63922), (57, 74032, 73147), (58, 26264, 23365), (59, 43145, 39816), (60, 66007, 63931), (61, 51759, 48619), (62, 70821, 69383), (63, 34425, 31185)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 51761, 48624), (65, 66009, 63942), (66, 59567, 56882), (67, 70822, 69394), (68, 19177, 16783), (69, 34427, 31191), (70, 59569, 56891), (71, 43151, 39831)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 66012, 63955), (73, 26269, 23375), (74, 43153, 39836), (75, 59571, 56902), (76, 51768, 48645), (77, 66013, 63966), (78, 13421, 11559), (79, 26271, 23381)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 51770, 48654), (81, 34433, 31206), (82, 59574, 56915), (83, 19182, 16793), (84, 34435, 31211), (85, 51772, 48665), (86, 43160, 39857), (87, 59575, 56926)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 2181, 1778), (89, 59576, 56987), (90, 51776, 48723), (91, 43164, 39905), (92, 34441, 31253), (93, 5830, 4887), (94, 70823, 69485), (95, 66015, 64055)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 59579, 57001), (97, 51780, 48738), (98, 13426, 11581), (99, 19188, 16824), (100, 59582, 57011), (101, 51786, 48747), (102, 43175, 39929), (103, 34451, 31274)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 9022, 7667), (105, 19191, 16832), (106, 74033, 73251), (107, 70826, 69510), (108, 66021, 64086), (109, 59589, 57034), (110, 26288, 23444), (111, 59590, 57040)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 66023, 64095), (113, 70828, 69520), (114, 74035, 73262), (115, 19193, 16835), (116, 26290, 23448), (117, 34457, 31293), (118, 43183, 39955), (119, 51796, 48779)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 3633, 3006), (121, 59593, 57056), (122, 26292, 23458), (123, 5834, 4895), (124, 66026, 64108), (125, 34460, 31308), (126, 9026, 7676), (127, 70831, 69529)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab18 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab18 wordAt3) = true :=
  (all_append_true (sRow Parts.lab18 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab18 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab18 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab18 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab18 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab18 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab18 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab18 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab18 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab18 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab18 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab18 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab18 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab18 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab18 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab18.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab18.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab18, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S18
