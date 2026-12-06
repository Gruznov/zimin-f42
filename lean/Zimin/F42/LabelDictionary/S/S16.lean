import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S16: the check (S) of the labels of ranks 2048 … 2175

The check (S) for the literal part `Parts.lab16`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S16
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 42980, 39033), (1, 51634, 47829), (2, 59486, 56147), (3, 26083, 22767), (4, 34239, 30472), (5, 42983, 39037), (6, 51636, 47832), (7, 19021, 16309)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 26086, 22772), (9, 34242, 30476), (10, 42985, 39040), (11, 13298, 11206), (12, 19024, 16314), (13, 26089, 22776), (14, 34244, 30479), (15, 700, 544)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 51637, 47858), (17, 59487, 56169), (18, 65968, 63340), (19, 70805, 68932), (20, 42988, 39071), (21, 51640, 47863), (22, 59490, 56173), (23, 65970, 63343)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 34248, 30509), (25, 42991, 39076), (26, 51643, 47867), (27, 59492, 56176), (28, 26095, 22804), (29, 34251, 30514), (30, 42994, 39080), (31, 51645, 47870)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 2156, 1720), (33, 5771, 4731), (34, 8933, 7426), (35, 13308, 11236), (36, 19038, 16353), (37, 26107, 22824), (38, 43005, 39099), (39, 51652, 47889)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 59496, 56195), (41, 65972, 63359), (42, 19041, 16356), (43, 34266, 30540), (44, 43008, 39108), (45, 51655, 47899), (46, 59498, 56205), (47, 13313, 11242)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 26111, 22834), (49, 34269, 30549), (50, 43011, 39118), (51, 51657, 47909), (52, 8940, 7434), (53, 19045, 16366), (54, 26114, 22843), (55, 34272, 30559)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 43013, 39128), (57, 1252, 988), (58, 59499, 56263), (59, 65973, 63420), (60, 70806, 68995), (61, 74029, 72891), (62, 51660, 47961), (63, 59502, 56268)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 65976, 63424), (65, 70808, 68998), (66, 43017, 39167), (67, 51663, 47966), (68, 59505, 56272), (69, 65978, 63427), (70, 34278, 30593), (71, 43020, 39172)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 51666, 47970), (73, 59507, 56275), (74, 3596, 2915), (75, 59508, 56300), (76, 51670, 47993), (77, 43026, 39193), (78, 34285, 30612), (79, 8944, 7450)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 65979, 63464), (81, 59511, 56310), (82, 51674, 48004), (83, 43031, 39204), (84, 13321, 11272), (85, 70809, 69039), (86, 65982, 63474), (87, 59515, 56321)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 51679, 48015), (89, 19055, 16403), (90, 74030, 72931), (91, 70812, 69049), (92, 65986, 63485), (93, 59520, 56332), (94, 26129, 22896), (95, 34293, 30633)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 26132, 22898), (97, 19060, 16408), (98, 13328, 11279), (99, 2161, 1730), (100, 43038, 39230), (101, 34296, 30643), (102, 26136, 22909), (103, 19065, 16419)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 3599, 2923), (105, 51684, 48042), (106, 43041, 39240), (107, 34300, 30654), (108, 26141, 22920), (109, 5784, 4762), (110, 59521, 56356), (111, 51687, 48052)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 43045, 39251), (113, 34305, 30665), (114, 8954, 7471), (115, 13336, 11300), (116, 26146, 22935), (117, 51688, 48066), (118, 34307, 30676), (119, 59522, 56374)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 19074, 16441), (121, 34309, 30681), (122, 51690, 48077), (123, 43050, 39274), (124, 59523, 56385), (125, 8957, 7475), (126, 19076, 16447), (127, 43052, 39283)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab16 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab16 wordAt3) = true :=
  (all_append_true (sRow Parts.lab16 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab16 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab16 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab16 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab16 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab16 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab16 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab16 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab16 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab16 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab16 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab16 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab16 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab16 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab16 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab16.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab16.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab16, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S16
