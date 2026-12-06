import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S09: the check (S) of the labels of ranks 1152 … 1279

The check (S) for the literal part `Parts.lab09`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S09
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 57529, 60242), (1, 64461, 66563), (2, 69762, 71233), (3, 11962, 13826), (4, 5095, 6045), (5, 23991, 26902), (6, 31893, 35153), (7, 40568, 43921)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 49356, 52528), (9, 11965, 13834), (10, 7955, 9326), (11, 40574, 43930), (12, 49359, 52538), (13, 57535, 60273), (14, 64464, 66588), (15, 3150, 3784)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 24001, 26923), (17, 31904, 35177), (18, 40578, 43945), (19, 49362, 52552), (20, 1083, 1332), (21, 49363, 52613), (22, 31908, 35225), (23, 40582, 44003)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 24007, 26965), (25, 11971, 13865), (26, 49364, 52624), (27, 24009, 26970), (28, 40584, 44014), (29, 17311, 19753), (30, 7960, 9348), (31, 57537, 60362)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 40586, 44023), (33, 49367, 52637), (34, 31915, 35246), (35, 17313, 19759), (36, 57538, 60373), (37, 31917, 35251), (38, 49369, 52648), (39, 24015, 26985)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 11976, 13875), (41, 64465, 66679), (42, 49371, 52657), (43, 57541, 60386), (44, 40593, 44044), (45, 24017, 26991), (46, 64466, 66690), (47, 40595, 44049)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 57543, 60397), (49, 31923, 35266), (50, 17318, 19769), (51, 69763, 71337), (52, 57545, 60406), (53, 64469, 66703), (54, 49378, 52678), (55, 31925, 35272)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 69764, 71348), (57, 49380, 52683), (58, 64471, 66714), (59, 40601, 44064), (60, 24022, 27001), (61, 11980, 13881), (62, 40602, 44072), (63, 49382, 52696)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 57550, 60430), (65, 64472, 66729), (66, 7966, 9356), (67, 3154, 3795), (68, 17324, 19787), (69, 24028, 27022), (70, 31935, 35302), (71, 40609, 44095)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 7969, 9364), (73, 5107, 6073), (74, 31941, 35311), (75, 40612, 44105), (76, 49388, 52727), (77, 57553, 60455), (78, 1882, 2292), (79, 17334, 19808)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 24039, 27046), (81, 31945, 35326), (82, 40615, 44119), (83, 606, 754), (84, 40616, 44180), (85, 24043, 27094), (86, 31949, 35384), (87, 17340, 19850)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 7975, 9395), (89, 40617, 44191), (90, 17342, 19855), (91, 31951, 35395), (92, 11997, 13944), (93, 5112, 6095), (94, 49390, 52816), (95, 31953, 35404)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 40620, 44204), (97, 24050, 27115), (98, 11999, 13950), (99, 49391, 52827), (100, 24052, 27120), (101, 40622, 44215), (102, 17348, 19870), (103, 7980, 9405)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 57554, 60546), (105, 40624, 44224), (106, 49394, 52840), (107, 31960, 35425), (108, 17350, 19876), (109, 57555, 60557), (110, 31962, 35430), (111, 49396, 52851)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 24058, 27135), (113, 12004, 13960), (114, 64473, 66833), (115, 49398, 52860), (116, 57558, 60570), (117, 40631, 44245), (118, 24060, 27141), (119, 64474, 66844)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 40633, 44250), (121, 57560, 60581), (122, 31968, 35445), (123, 17355, 19886), (124, 7984, 9411), (125, 31969, 35453), (126, 40635, 44263), (127, 49403, 52884)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab09 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab09 wordAt3) = true :=
  (all_append_true (sRow Parts.lab09 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab09 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab09 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab09 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab09 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab09 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab09 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab09 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab09 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab09 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab09 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab09 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab09 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab09 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab09 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab09.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab09.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab09, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S09
