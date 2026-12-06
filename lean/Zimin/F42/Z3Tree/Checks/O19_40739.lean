import Zimin.F42.Z3Full.Rows303

/-!
# Full tree — order / length checks `O19_40739`: IDs 40739 … 40994

`chunk_checked`: the length of `wordAt3 k` equals its class `lenOf3 k` and, below 77380, the shortlex key strictly
increases from `k` to `k + 1` (`ordOk3`), over `List.range' 40739 256`, in 16 explicit parts of at most 16 IDs
by `decide +kernel` (kernel reduction only) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.O19_40739
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Full
def part0 : List ℕ := [40739, 40740, 40741, 40742, 40743, 40744, 40745, 40746, 40747, 40748, 40749, 40750, 40751, 40752, 40753, 40754]
def part1 : List ℕ := [40755, 40756, 40757, 40758, 40759, 40760, 40761, 40762, 40763, 40764, 40765, 40766, 40767, 40768, 40769, 40770]
def part2 : List ℕ := [40771, 40772, 40773, 40774, 40775, 40776, 40777, 40778, 40779, 40780, 40781, 40782, 40783, 40784, 40785, 40786]
def part3 : List ℕ := [40787, 40788, 40789, 40790, 40791, 40792, 40793, 40794, 40795, 40796, 40797, 40798, 40799, 40800, 40801, 40802]
def part4 : List ℕ := [40803, 40804, 40805, 40806, 40807, 40808, 40809, 40810, 40811, 40812, 40813, 40814, 40815, 40816, 40817, 40818]
def part5 : List ℕ := [40819, 40820, 40821, 40822, 40823, 40824, 40825, 40826, 40827, 40828, 40829, 40830, 40831, 40832, 40833, 40834]
def part6 : List ℕ := [40835, 40836, 40837, 40838, 40839, 40840, 40841, 40842, 40843, 40844, 40845, 40846, 40847, 40848, 40849, 40850]
def part7 : List ℕ := [40851, 40852, 40853, 40854, 40855, 40856, 40857, 40858, 40859, 40860, 40861, 40862, 40863, 40864, 40865, 40866]
def part8 : List ℕ := [40867, 40868, 40869, 40870, 40871, 40872, 40873, 40874, 40875, 40876, 40877, 40878, 40879, 40880, 40881, 40882]
def part9 : List ℕ := [40883, 40884, 40885, 40886, 40887, 40888, 40889, 40890, 40891, 40892, 40893, 40894, 40895, 40896, 40897, 40898]
def part10 : List ℕ := [40899, 40900, 40901, 40902, 40903, 40904, 40905, 40906, 40907, 40908, 40909, 40910, 40911, 40912, 40913, 40914]
def part11 : List ℕ := [40915, 40916, 40917, 40918, 40919, 40920, 40921, 40922, 40923, 40924, 40925, 40926, 40927, 40928, 40929, 40930]
def part12 : List ℕ := [40931, 40932, 40933, 40934, 40935, 40936, 40937, 40938, 40939, 40940, 40941, 40942, 40943, 40944, 40945, 40946]
def part13 : List ℕ := [40947, 40948, 40949, 40950, 40951, 40952, 40953, 40954, 40955, 40956, 40957, 40958, 40959, 40960, 40961, 40962]
def part14 : List ℕ := [40963, 40964, 40965, 40966, 40967, 40968, 40969, 40970, 40971, 40972, 40973, 40974, 40975, 40976, 40977, 40978]
def part15 : List ℕ := [40979, 40980, 40981, 40982, 40983, 40984, 40985, 40986, 40987, 40988, 40989, 40990, 40991, 40992, 40993, 40994]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem parts_exact : allParts = List.range' 40739 256 := by decide +kernel
theorem part0_checked : part0.all ordOk3 = true := by decide +kernel
theorem part1_checked : part1.all ordOk3 = true := by decide +kernel
theorem part2_checked : part2.all ordOk3 = true := by decide +kernel
theorem part3_checked : part3.all ordOk3 = true := by decide +kernel
theorem part4_checked : part4.all ordOk3 = true := by decide +kernel
theorem part5_checked : part5.all ordOk3 = true := by decide +kernel
theorem part6_checked : part6.all ordOk3 = true := by decide +kernel
theorem part7_checked : part7.all ordOk3 = true := by decide +kernel
theorem part8_checked : part8.all ordOk3 = true := by decide +kernel
theorem part9_checked : part9.all ordOk3 = true := by decide +kernel
theorem part10_checked : part10.all ordOk3 = true := by decide +kernel
theorem part11_checked : part11.all ordOk3 = true := by decide +kernel
theorem part12_checked : part12.all ordOk3 = true := by decide +kernel
theorem part13_checked : part13.all ordOk3 = true := by decide +kernel
theorem part14_checked : part14.all ordOk3 = true := by decide +kernel
theorem part15_checked : part15.all ordOk3 = true := by decide +kernel
theorem chunk_checked : (List.range' 40739 256).all ordOk3 = true := by
  rw [← parts_exact]
  exact (all_append_true ordOk3 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true ordOk3 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true ordOk3 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true ordOk3 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true ordOk3 part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true ordOk3 part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true ordOk3 part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true ordOk3 part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true ordOk3 part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true ordOk3 part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true ordOk3 part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true ordOk3 part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true ordOk3 part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true ordOk3 part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true ordOk3 part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.O19_40739
