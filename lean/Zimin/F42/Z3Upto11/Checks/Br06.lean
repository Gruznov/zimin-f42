import Zimin.F42.Z3Upto11.Rows

/-!
# Z3Upto11 — check module `Br06`: IDs 768 … 895

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) and every live
child below 2559 (`brOkN`), over `List.range' 768 128`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto11.Checks.Br06
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783]
def part1 : List ℕ := [784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799]
def part2 : List ℕ := [800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815]
def part3 : List ℕ := [816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831]
def part4 : List ℕ := [832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847]
def part5 : List ℕ := [848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863]
def part6 : List ℕ := [864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879]
def part7 : List ℕ := [880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 768 128 := by decide
theorem part0_checked : part0.all brOkN = true := by decide
theorem part1_checked : part1.all brOkN = true := by decide
theorem part2_checked : part2.all brOkN = true := by decide
theorem part3_checked : part3.all brOkN = true := by decide
theorem part4_checked : part4.all brOkN = true := by decide
theorem part5_checked : part5.all brOkN = true := by decide
theorem part6_checked : part6.all brOkN = true := by decide
theorem part7_checked : part7.all brOkN = true := by decide
theorem chunk_checked : (List.range' 768 128).all brOkN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkN part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true brOkN part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true brOkN part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true brOkN part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true brOkN part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true brOkN part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true brOkN part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto11.Checks.Br06
