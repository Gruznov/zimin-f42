import Zimin.F42.Z3Upto11.Rows

/-!
# Z3Upto11 — check module `Br05`: IDs 640 … 767

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) and every live
child below 2559 (`brOkN`), over `List.range' 640 128`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto11.Checks.Br05
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655]
def part1 : List ℕ := [656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671]
def part2 : List ℕ := [672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687]
def part3 : List ℕ := [688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703]
def part4 : List ℕ := [704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719]
def part5 : List ℕ := [720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735]
def part6 : List ℕ := [736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751]
def part7 : List ℕ := [752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 640 128 := by decide
theorem part0_checked : part0.all brOkN = true := by decide
theorem part1_checked : part1.all brOkN = true := by decide
theorem part2_checked : part2.all brOkN = true := by decide
theorem part3_checked : part3.all brOkN = true := by decide
theorem part4_checked : part4.all brOkN = true := by decide
theorem part5_checked : part5.all brOkN = true := by decide
theorem part6_checked : part6.all brOkN = true := by decide
theorem part7_checked : part7.all brOkN = true := by decide
theorem chunk_checked : (List.range' 640 128).all brOkN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkN part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true brOkN part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true brOkN part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true brOkN part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true brOkN part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true brOkN part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true brOkN part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto11.Checks.Br05
