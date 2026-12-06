import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S01: the check (S) of the labels of ranks 128 … 255

The check (S) for the literal part `Parts.lab01`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S01
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 21908, 22484), (1, 55218, 55795), (2, 137, 149), (3, 906, 973), (4, 4433, 4683), (5, 21909, 22627), (6, 29488, 30294), (7, 37987, 38828)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 46802, 47608), (9, 10656, 11130), (10, 15600, 16208), (11, 21913, 22636), (12, 29492, 30305), (13, 2706, 2876), (14, 15604, 16218), (15, 21916, 22649)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 29494, 30321), (17, 37990, 38858), (18, 7007, 7362), (19, 10662, 11145), (20, 15607, 16227), (21, 21919, 22660), (22, 1595, 1706), (23, 7010, 7373)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 15609, 16248), (25, 46803, 47705), (26, 55219, 56025), (27, 62567, 63219), (28, 68372, 68840), (29, 29497, 30374), (30, 37993, 38925), (31, 46806, 47714)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 55222, 56036), (33, 15612, 16252), (34, 29500, 30382), (35, 46808, 47726), (36, 21925, 22698), (37, 37998, 38941), (38, 55223, 56060), (39, 29504, 30389)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 46811, 47740), (41, 62569, 63266), (42, 38002, 38948), (43, 55226, 56074), (44, 68373, 68894), (45, 4441, 4700), (46, 10669, 11170), (47, 21929, 22712)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 29507, 30407), (49, 38004, 38970), (50, 46815, 47772), (51, 10671, 11173), (52, 15618, 16270), (53, 21932, 22722), (54, 29510, 30421), (55, 2712, 2887)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 7017, 7389), (57, 15621, 16283), (58, 4446, 4709), (59, 10676, 11190), (60, 21934, 22747), (61, 7021, 7396), (62, 15624, 16297), (63, 29511, 30457)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 10680, 11197), (65, 21937, 22761), (66, 38006, 39031), (67, 501, 543), (68, 2716, 2898), (69, 21939, 22785), (70, 29514, 30491), (71, 38007, 39057)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 46816, 47851), (73, 7025, 7412), (74, 10683, 11218), (75, 15630, 16330), (76, 21942, 22797), (77, 1601, 1719), (78, 15632, 16339), (79, 21943, 22810)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 29517, 30522), (81, 38009, 39090), (82, 4454, 4730), (83, 7030, 7425), (84, 10690, 11235), (85, 15637, 16352), (86, 913, 987), (87, 4457, 4741)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 15638, 16374), (89, 29520, 30571), (90, 38010, 39144), (91, 46817, 47940), (92, 55228, 56249), (93, 10694, 11255), (94, 15640, 16379), (95, 21950, 22862)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 29523, 30586), (97, 2723, 2914), (98, 10697, 11263), (99, 46819, 47979), (100, 55229, 56287), (101, 62572, 63444), (102, 68374, 69017), (103, 21953, 22875)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 29525, 30605), (105, 38015, 39188), (106, 46822, 47991), (107, 7038, 7449), (108, 21956, 22884), (109, 46823, 48000), (110, 10700, 11271), (111, 29529, 30622)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 55232, 56317), (113, 15649, 16402), (114, 38020, 39214), (115, 62574, 63481), (116, 21960, 22895), (117, 46827, 48025), (118, 68375, 69056), (119, 1606, 1729)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 7041, 7459), (121, 21961, 22905), (122, 2726, 2922), (123, 10704, 11289), (124, 29533, 30650), (125, 4465, 4761), (126, 15654, 16429), (127, 38023, 39247)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab01 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab01 wordAt3) = true :=
  (all_append_true (sRow Parts.lab01 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab01 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab01 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab01 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab01 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab01 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab01 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab01 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab01 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab01 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab01 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab01 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab01 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab01 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab01 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab01.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab01.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab01, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S01
