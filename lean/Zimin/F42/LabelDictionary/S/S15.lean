import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S15: the check (S) of the labels of ranks 1920 … 2047

The check (S) for the literal part `Parts.lab15`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S15
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 51427, 47390), (1, 59301, 55750), (2, 65821, 63008), (3, 70703, 68700), (4, 42774, 38598), (5, 51430, 47395), (6, 59304, 55754), (7, 65823, 63011)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 34049, 30077), (9, 42777, 38603), (10, 51433, 47399), (11, 59306, 55757), (12, 3558, 2837), (13, 5720, 4630), (14, 8859, 7277), (15, 13204, 11024)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 18900, 16065), (17, 34062, 30095), (18, 25935, 22458), (19, 18903, 16068), (20, 13209, 11029), (21, 1238, 962), (22, 42789, 38626), (23, 34064, 30103)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 25938, 22467), (25, 18907, 16077), (26, 2137, 1685), (27, 51441, 47427), (28, 42791, 38634), (29, 34067, 30112), (30, 25942, 22476), (31, 3564, 2849)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 59310, 55789), (33, 51443, 47435), (34, 42794, 38643), (35, 34071, 30121), (36, 5729, 4647), (37, 8872, 7298), (38, 18915, 16095), (39, 51444, 47454)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 59311, 55810), (41, 65825, 63057), (42, 70704, 68734), (43, 34073, 30134), (44, 42797, 38663), (45, 51447, 47459), (46, 59314, 55814), (47, 18918, 16099)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 34076, 30140), (49, 51449, 47466), (50, 25952, 22499), (51, 42802, 38674), (52, 59315, 55825), (53, 34080, 30147), (54, 51452, 47475), (55, 65827, 63072)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 42806, 38681), (57, 59318, 55834), (58, 70705, 68747), (59, 5732, 4651), (60, 13223, 11060), (61, 42808, 38696), (62, 51456, 47496), (63, 59320, 55848)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 65830, 63086), (65, 25957, 22514), (66, 34085, 30166), (67, 42811, 38701), (68, 51459, 47500), (69, 13226, 11064), (70, 25960, 22520), (71, 42813, 38708)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 18927, 16119), (73, 34090, 30177), (74, 51460, 47511), (75, 25964, 22527), (76, 42816, 38717), (77, 59322, 55863), (78, 34094, 30184), (79, 51463, 47520)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 65831, 63099), (81, 3569, 2856), (82, 8879, 7315), (83, 34096, 30199), (84, 42820, 38738), (85, 51465, 47534), (86, 59325, 55877), (87, 18932, 16134)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 25969, 22546), (89, 34099, 30204), (90, 42823, 38742), (91, 8882, 7319), (92, 18935, 16140), (93, 34101, 30211), (94, 13235, 11084), (95, 25974, 22557)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 42824, 38753), (97, 18939, 16147), (98, 34104, 30220), (99, 51467, 47549), (100, 25978, 22564), (101, 42827, 38762), (102, 59326, 55890), (103, 2144, 1694)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 5739, 4668), (105, 25980, 22579), (106, 34108, 30241), (107, 42829, 38776), (108, 51470, 47563), (109, 13240, 11099), (110, 18944, 16166), (111, 25983, 22584)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 34111, 30245), (113, 5742, 4672), (114, 13243, 11105), (115, 25985, 22591), (116, 8891, 7339), (117, 18949, 16177), (118, 34112, 30256), (119, 13247, 11112)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 25988, 22600), (121, 42831, 38791), (122, 18953, 16184), (123, 34115, 30265), (124, 51471, 47576), (125, 1245, 974), (126, 2150, 1707), (127, 34236, 30467)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab15 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab15 wordAt3) = true :=
  (all_append_true (sRow Parts.lab15 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab15 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab15 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab15 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab15 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab15 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab15 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab15 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab15 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab15 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab15 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab15 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab15 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab15 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab15 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab15.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab15.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab15, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S15
