import Zimin.F42.LabelDictionary.Parts
import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.Z3Full.Rows303
import Zimin.F42.Z3Upto11.Bounded

/-!
# Boundary and dictionary — S27: the check (S) of the labels of ranks 3456 … 3501

The check (S) for the literal part `Parts.lab27`: each row `(r, k₁, k₂)` says that the word of local index `r` of the
part is an instance of Z₃ and that its `dropLast` and `tail` are the table words `k₁`, `k₂` (indices found by the
untrusted generator, checked here by the kernel). `part_minimal` turns the Boolean facts into minimality of every word
of the part, given freeness of the table words (`FullTree.free_all`, supplied in `Dictionary`). 6 declarations of at
most 8 rows.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.S.S27
open Words Z3Upto11 Z3Full

def part0 : List (ℕ × ℕ × ℕ) := [(0, 6517, 6351), (1, 36848, 36442), (2, 28375, 27992), (3, 20907, 20566), (4, 14759, 14479), (5, 61875, 61545), (6, 54316, 53941), (7, 45739, 45340)]
def part1 : List (ℕ × ℕ × ℕ) := [(8, 36852, 36454), (9, 9999, 9780), (10, 1453, 1406), (11, 20910, 20586), (12, 14762, 14492), (13, 10002, 9788), (14, 6522, 6363), (15, 45740, 45377)]
def part2 : List (ℕ × ℕ × ℕ) := [(16, 36854, 36491), (17, 28381, 28035), (18, 20913, 20599), (19, 14765, 14501), (20, 4101, 3990), (21, 72208, 72047), (22, 54318, 54004), (23, 28383, 28049)]
def part3 : List (ℕ × ℕ × ℕ) := [(24, 67900, 67686), (25, 45743, 45407), (26, 20916, 20610), (27, 61878, 61620), (28, 36858, 36519), (29, 14769, 14510), (30, 54321, 54026), (31, 28387, 28059)]
def part4 : List (ℕ × ℕ × ℕ) := [(32, 10008, 9802), (33, 54322, 54035), (34, 45747, 45430), (35, 36862, 36534), (36, 28390, 28067), (37, 72209, 72088), (38, 67902, 67724), (39, 61881, 61651)]
def part5 : List (ℕ × ℕ × ℕ) := [(40, 54325, 54047), (41, 20922, 20623), (42, 6527, 6373), (43, 824, 796), (44, 122, 118), (45, 126, 126)]
def allParts : List (ℕ × ℕ × ℕ) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5)))))
theorem part0_checked : part0.all (sRow Parts.lab27 wordAt3) = true := by decide +kernel
theorem part1_checked : part1.all (sRow Parts.lab27 wordAt3) = true := by decide +kernel
theorem part2_checked : part2.all (sRow Parts.lab27 wordAt3) = true := by decide +kernel
theorem part3_checked : part3.all (sRow Parts.lab27 wordAt3) = true := by decide +kernel
theorem part4_checked : part4.all (sRow Parts.lab27 wordAt3) = true := by decide +kernel
theorem part5_checked : part5.all (sRow Parts.lab27 wordAt3) = true := by decide +kernel
theorem rows_checked : allParts.all (sRow Parts.lab27 wordAt3) = true :=
  (all_append_true (sRow Parts.lab27 wordAt3) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5)))))).mpr ⟨part0_checked, (all_append_true (sRow Parts.lab27 wordAt3) part1 (part2 ++ (part3 ++ (part4 ++ (part5))))).mpr ⟨part1_checked, (all_append_true (sRow Parts.lab27 wordAt3) part2 (part3 ++ (part4 ++ (part5)))).mpr ⟨part2_checked, (all_append_true (sRow Parts.lab27 wordAt3) part3 (part4 ++ (part5))).mpr ⟨part3_checked, (all_append_true (sRow Parts.lab27 wordAt3) part4 (part5)).mpr ⟨part4_checked, part5_checked⟩⟩⟩⟩⟩
theorem rows_ranks : allParts.map Prod.fst = List.range' 0 46 := by decide +kernel
theorem part_length : Parts.lab27.length = 46 := by decide +kernel
theorem rows_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) :
    ∀ t ∈ allParts, FactorMinimal3 (Parts.lab27.getD t.1 []) :=
  fun _ ht => sRow_sound hfree (List.all_eq_true.mp rows_checked _ ht)
theorem part_minimal (hfree : ∀ k, Free 3 (wordAt3 k)) : ∀ z ∈ Parts.lab27, FactorMinimal3 z :=
  scov_all part_length (scov_of_rows (rows_minimal hfree) rows_ranks)
end Zimin.F42.LabelDictionary.S.S27
