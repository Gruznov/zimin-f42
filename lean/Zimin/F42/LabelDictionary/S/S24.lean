import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S24: the check (S) of the labels of ranks 3072 … 3199

The check (S) for the literal part `Parts.lab24`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S24
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 74165, 73676), (1, 71057, 70240), (2, 66366, 65172), (3, 60045, 58477), (4, 26804, 25079), (5, 6029, 5450), (6, 748, 656), (7, 72198, 71060)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 54231, 52331), (9, 28205, 26806), (10, 45619, 43758), (11, 20735, 19636), (12, 61828, 60060), (13, 36702, 35028), (14, 54235, 52347), (15, 28208, 26813)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 9866, 9299), (17, 54236, 52357), (18, 20738, 19644), (19, 72199, 71086), (20, 45624, 43781), (21, 14606, 13797), (22, 61831, 60087), (23, 28211, 26827)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 54239, 52371), (25, 20741, 19650), (26, 6416, 6035), (27, 54240, 52380), (28, 36709, 35060), (29, 45629, 43802), (30, 28215, 26839), (31, 72200, 71112)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 61833, 60113), (33, 45631, 43808), (34, 54244, 52395), (35, 36714, 35068), (36, 14610, 13806), (37, 54245, 52407), (38, 28219, 26848), (39, 45635, 43824)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 20747, 19665), (41, 61836, 60141), (42, 36718, 35083), (43, 72201, 71140), (44, 54248, 52423), (45, 28223, 26855), (46, 9872, 9311), (47, 2432, 2280)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 67881, 66556), (49, 45638, 43898), (50, 20750, 19691), (51, 36722, 35139), (52, 14615, 13827), (53, 54251, 52514), (54, 28227, 26897), (55, 45642, 43914)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 20753, 19698), (57, 6420, 6046), (58, 45643, 43924), (59, 14618, 13835), (60, 67882, 66582), (61, 36727, 35162), (62, 9877, 9327), (63, 54254, 52541)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 20756, 19712), (65, 45646, 43938), (66, 14621, 13841), (67, 4026, 3785), (68, 45647, 43947), (69, 28234, 26929), (70, 36732, 35183), (71, 20760, 19724)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 67883, 66608), (73, 54256, 52567), (74, 36734, 35189), (75, 45651, 43962), (76, 28239, 26937), (77, 9881, 9336), (78, 45652, 43974), (79, 20764, 19733)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 36738, 35205), (81, 14627, 13856), (82, 54259, 52595), (83, 28243, 26952), (84, 67884, 66636), (85, 45655, 43990), (86, 20768, 19740), (87, 6426, 6058)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 1422, 1333), (89, 61846, 60423), (90, 36741, 35279), (91, 14630, 13882), (92, 28247, 27008), (93, 9886, 9357), (94, 45658, 44081), (95, 20772, 19782)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 36745, 35295), (97, 14633, 13889), (98, 4030, 3796), (99, 36746, 35305), (100, 9889, 9365), (101, 61847, 60449), (102, 28252, 27031), (103, 6431, 6074)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 45661, 44108), (105, 14636, 13903), (106, 36749, 35319), (107, 9892, 9371), (108, 2438, 2293), (109, 36750, 35328), (110, 20779, 19814), (111, 28257, 27052)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 14640, 13915), (113, 61848, 60475), (114, 45663, 44134), (115, 28259, 27058), (116, 36754, 35343), (117, 20784, 19822), (118, 6435, 6083), (119, 36755, 35355)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 14644, 13924), (121, 28263, 27074), (122, 9898, 9386), (123, 45666, 44162), (124, 20788, 19837), (125, 61849, 60503), (126, 36758, 35371), (127, 14648, 13931)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab24 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab24 wordAt3) = true :=
  (all_append_true (sRow Parts.lab24 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab24 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab24 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab24 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab24 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab24 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab24 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab24 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab24 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab24 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab24 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab24 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab24 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab24 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab24 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab24.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab24.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab24, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S24
