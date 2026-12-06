import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S00: the check (S) of the labels of ranks 0 … 127

The check (S) for the literal part `Parts.lab00`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 16 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S00
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 63, 63), (1, 67, 71), (2, 489, 517), (3, 4394, 4548), (4, 15545, 15844), (5, 46776, 47054), (6, 55204, 55434), (7, 62559, 62737)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 68368, 68489), (9, 21859, 22182), (10, 29445, 29773), (11, 37954, 38271), (12, 46779, 47066), (13, 6957, 7163), (14, 21862, 22190), (15, 46780, 47075)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 10608, 10867), (17, 29449, 29788), (18, 55207, 55465), (19, 15551, 15857), (20, 37958, 38294), (21, 62561, 62775), (22, 21866, 22200), (23, 46783, 47097)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 68369, 68530), (25, 2676, 2787), (26, 10612, 10876), (27, 15554, 15868), (28, 21868, 22214), (29, 29453, 29816), (30, 37961, 38324), (31, 4399, 4558)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 6963, 7177), (33, 10615, 10885), (34, 15557, 15881), (35, 894, 941), (36, 6966, 7185), (37, 29455, 29853), (38, 37962, 38361), (39, 46785, 47160)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 55210, 55540), (41, 10618, 10898), (42, 15560, 15901), (43, 21874, 22257), (44, 29459, 29865), (45, 4404, 4570), (46, 21877, 22266), (47, 29461, 29876)]
def part6 : List (ℕ × ℕ × ℕ) := [(48, 37966, 38388), (49, 46787, 47189), (50, 6971, 7194), (51, 10623, 10911), (52, 15566, 15918), (53, 21880, 22278), (54, 1576, 1654), (55, 6974, 7202)]
def part7 : List (ℕ × ℕ × ℕ) := [(56, 21881, 22287), (57, 2684, 2804), (58, 10627, 10926), (59, 29464, 29907), (60, 4410, 4583), (61, 15570, 15941), (62, 37968, 38426), (63, 6978, 7212)]
def part8 : List (ℕ × ℕ × ℕ) := [(64, 21884, 22309), (65, 46788, 47230), (66, 262, 280), (67, 2688, 2816), (68, 15573, 15975), (69, 21886, 22346), (70, 29467, 29968), (71, 37970, 38485)]
def part9 : List (ℕ × ℕ × ℕ) := [(72, 46789, 47283), (73, 4414, 4600), (74, 6981, 7235), (75, 10633, 10966), (76, 15576, 15988), (77, 1582, 1668), (78, 10635, 10973), (79, 46790, 47314)]
def part10 : List (ℕ × ℕ × ℕ) := [(80, 55211, 55679), (81, 62563, 62948), (82, 68370, 68653), (83, 15578, 15999), (84, 21890, 22379), (85, 29471, 30009), (86, 37974, 38530), (87, 2692, 2824)]
def part11 : List (ℕ × ℕ × ℕ) := [(88, 15581, 16007), (89, 46793, 47334), (90, 4419, 4612), (91, 21894, 22393), (92, 55214, 55704), (93, 6988, 7252), (94, 29475, 30030), (95, 62565, 62976)]
def part12 : List (ℕ × ℕ × ℕ) := [(96, 10641, 10990), (97, 37978, 38558), (98, 68371, 68683), (99, 495, 529), (100, 4422, 4621), (101, 29477, 30057), (102, 37979, 38581), (103, 46797, 47379)]
def part13 : List (ℕ × ℕ × ℕ) := [(104, 55217, 55741), (105, 6991, 7265), (106, 10643, 11008), (107, 15586, 16045), (108, 21899, 22434), (109, 2697, 2836), (110, 21900, 22442), (111, 29480, 30083)]
def part14 : List (ℕ × ℕ × ℕ) := [(112, 37982, 38611), (113, 46799, 47409), (114, 4426, 4629), (115, 6996, 7276), (116, 10649, 11023), (117, 15592, 16064), (118, 903, 961), (119, 6999, 7284)]
def part15 : List (ℕ × ℕ × ℕ) := [(120, 29484, 30101), (121, 1589, 1684), (122, 10652, 11037), (123, 37984, 38632), (124, 2702, 2848), (125, 15595, 16085), (126, 46800, 47433), (127, 4432, 4646)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem part0_checked : part0.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part6_checked : part6.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part7_checked : part7.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part8_checked : part8.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part9_checked : part9.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part10_checked : part10.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part11_checked : part11.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part12_checked : part12.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part13_checked : part13.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part14_checked : part14.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem part15_checked : part15.all (sRow Parts.lab00 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab00 wordAt3) = true :=
  (all_append_true (sRow Parts.lab00 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab00 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab00 wordAt3) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab00 wordAt3) part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab00 wordAt3) part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true (sRow Parts.lab00 wordAt3) part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true (sRow Parts.lab00 wordAt3) part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true (sRow Parts.lab00 wordAt3) part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true (sRow Parts.lab00 wordAt3) part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true (sRow Parts.lab00 wordAt3) part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true (sRow Parts.lab00 wordAt3) part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true (sRow Parts.lab00 wordAt3) part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true (sRow Parts.lab00 wordAt3) part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true (sRow Parts.lab00 wordAt3) part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true (sRow Parts.lab00 wordAt3) part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 128 := by decide +kernel
theorem part_length : Parts.lab00.length = 128 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab00.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab00, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S00
