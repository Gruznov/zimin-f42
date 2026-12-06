import Zimin.F42.Z3Full.Rows303

/-!
# Full tree — order / length checks `O20_50899`: IDs 50899 … 51154

`chunk_checked`: the length of `wordAt3 k` equals its class `lenOf3 k` and, below 77380, the shortlex key strictly
increases from `k` to `k + 1` (`ordOk3`), over `List.range' 50899 256`, in 16 explicit parts of at most 16 IDs
by `decide +kernel` (kernel reduction only) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.O20_50899
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Full
def part0 : List ℕ := [50899, 50900, 50901, 50902, 50903, 50904, 50905, 50906, 50907, 50908, 50909, 50910, 50911, 50912, 50913, 50914]
def part1 : List ℕ := [50915, 50916, 50917, 50918, 50919, 50920, 50921, 50922, 50923, 50924, 50925, 50926, 50927, 50928, 50929, 50930]
def part2 : List ℕ := [50931, 50932, 50933, 50934, 50935, 50936, 50937, 50938, 50939, 50940, 50941, 50942, 50943, 50944, 50945, 50946]
def part3 : List ℕ := [50947, 50948, 50949, 50950, 50951, 50952, 50953, 50954, 50955, 50956, 50957, 50958, 50959, 50960, 50961, 50962]
def part4 : List ℕ := [50963, 50964, 50965, 50966, 50967, 50968, 50969, 50970, 50971, 50972, 50973, 50974, 50975, 50976, 50977, 50978]
def part5 : List ℕ := [50979, 50980, 50981, 50982, 50983, 50984, 50985, 50986, 50987, 50988, 50989, 50990, 50991, 50992, 50993, 50994]
def part6 : List ℕ := [50995, 50996, 50997, 50998, 50999, 51000, 51001, 51002, 51003, 51004, 51005, 51006, 51007, 51008, 51009, 51010]
def part7 : List ℕ := [51011, 51012, 51013, 51014, 51015, 51016, 51017, 51018, 51019, 51020, 51021, 51022, 51023, 51024, 51025, 51026]
def part8 : List ℕ := [51027, 51028, 51029, 51030, 51031, 51032, 51033, 51034, 51035, 51036, 51037, 51038, 51039, 51040, 51041, 51042]
def part9 : List ℕ := [51043, 51044, 51045, 51046, 51047, 51048, 51049, 51050, 51051, 51052, 51053, 51054, 51055, 51056, 51057, 51058]
def part10 : List ℕ := [51059, 51060, 51061, 51062, 51063, 51064, 51065, 51066, 51067, 51068, 51069, 51070, 51071, 51072, 51073, 51074]
def part11 : List ℕ := [51075, 51076, 51077, 51078, 51079, 51080, 51081, 51082, 51083, 51084, 51085, 51086, 51087, 51088, 51089, 51090]
def part12 : List ℕ := [51091, 51092, 51093, 51094, 51095, 51096, 51097, 51098, 51099, 51100, 51101, 51102, 51103, 51104, 51105, 51106]
def part13 : List ℕ := [51107, 51108, 51109, 51110, 51111, 51112, 51113, 51114, 51115, 51116, 51117, 51118, 51119, 51120, 51121, 51122]
def part14 : List ℕ := [51123, 51124, 51125, 51126, 51127, 51128, 51129, 51130, 51131, 51132, 51133, 51134, 51135, 51136, 51137, 51138]
def part15 : List ℕ := [51139, 51140, 51141, 51142, 51143, 51144, 51145, 51146, 51147, 51148, 51149, 51150, 51151, 51152, 51153, 51154]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))
theorem parts_exact : allParts = List.range' 50899 256 := by decide +kernel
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
theorem chunk_checked : (List.range' 50899 256).all ordOk3 = true := by
  rw [← parts_exact]
  exact (all_append_true ordOk3 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))))).mpr ⟨part0_checked, (all_append_true ordOk3 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))))).mpr ⟨part1_checked, (all_append_true ordOk3 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))))).mpr ⟨part2_checked, (all_append_true ordOk3 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))))).mpr ⟨part3_checked, (all_append_true ordOk3 part4 (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))))).mpr ⟨part4_checked, (all_append_true ordOk3 part5 (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))))).mpr ⟨part5_checked, (all_append_true ordOk3 part6 (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))))).mpr ⟨part6_checked, (all_append_true ordOk3 part7 (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))))).mpr ⟨part7_checked, (all_append_true ordOk3 part8 (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))))).mpr ⟨part8_checked, (all_append_true ordOk3 part9 (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15))))))).mpr ⟨part9_checked, (all_append_true ordOk3 part10 (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15)))))).mpr ⟨part10_checked, (all_append_true ordOk3 part11 (part12 ++ (part13 ++ (part14 ++ (part15))))).mpr ⟨part11_checked, (all_append_true ordOk3 part12 (part13 ++ (part14 ++ (part15)))).mpr ⟨part12_checked, (all_append_true ordOk3 part13 (part14 ++ (part15))).mpr ⟨part13_checked, (all_append_true ordOk3 part14 (part15)).mpr ⟨part14_checked, part15_checked⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.O20_50899
