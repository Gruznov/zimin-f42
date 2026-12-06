import Zimin.F42.BlockCatalogue.UpperBlocks.B0951_0977.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0951_0977
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk16384 {r : LabelGraph.Row} (h : r ∈ r016384) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk16512 {r : LabelGraph.Row} (h : r ∈ r016512) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk16640 {r : LabelGraph.Row} (h : r ∈ r016640) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk16768 {r : LabelGraph.Row} (h : r ∈ r016768) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk38912 {r : LabelGraph.Row} (h : r ∈ r038912) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk39040 {r : LabelGraph.Row} (h : r ∈ r039040) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk39168 {r : LabelGraph.Row} (h : r ∈ r039168) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk39296 {r : LabelGraph.Row} (h : r ∈ r039296) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src951 : rows951 = (r016384.drop 115).take 13 ++ (r016512.drop 0).take 2 := by decide +kernel
theorem actual951 (r : LabelGraph.Row) (hr : r ∈ rows951) : r ∈ blockRows := by
  rw [src951] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk16384 (mem_slice rfl h)) (fun h => chunk16512 (mem_slice rfl h))

private theorem src952 : rows952 = (r016512.drop 2).take 10 := by decide +kernel
theorem actual952 (r : LabelGraph.Row) (hr : r ∈ rows952) : r ∈ blockRows := by
  rw [src952] at hr
  exact chunk16512 (mem_slice rfl hr)

private theorem src953 : rows953 = (r016512.drop 12).take 15 := by decide +kernel
theorem actual953 (r : LabelGraph.Row) (hr : r ∈ rows953) : r ∈ blockRows := by
  rw [src953] at hr
  exact chunk16512 (mem_slice rfl hr)

private theorem src954 : rows954 = (r016512.drop 27).take 15 := by decide +kernel
theorem actual954 (r : LabelGraph.Row) (hr : r ∈ rows954) : r ∈ blockRows := by
  rw [src954] at hr
  exact chunk16512 (mem_slice rfl hr)

private theorem src955 : rows955 = (r016512.drop 42).take 15 := by decide +kernel
theorem actual955 (r : LabelGraph.Row) (hr : r ∈ rows955) : r ∈ blockRows := by
  rw [src955] at hr
  exact chunk16512 (mem_slice rfl hr)

private theorem src956 : rows956 = (r016512.drop 57).take 15 := by decide +kernel
theorem actual956 (r : LabelGraph.Row) (hr : r ∈ rows956) : r ∈ blockRows := by
  rw [src956] at hr
  exact chunk16512 (mem_slice rfl hr)

private theorem src957 : rows957 = (r016512.drop 72).take 10 := by decide +kernel
theorem actual957 (r : LabelGraph.Row) (hr : r ∈ rows957) : r ∈ blockRows := by
  rw [src957] at hr
  exact chunk16512 (mem_slice rfl hr)

private theorem src958 : rows958 = (r016512.drop 82).take 15 := by decide +kernel
theorem actual958 (r : LabelGraph.Row) (hr : r ∈ rows958) : r ∈ blockRows := by
  rw [src958] at hr
  exact chunk16512 (mem_slice rfl hr)

private theorem src959 : rows959 = (r016512.drop 97).take 15 := by decide +kernel
theorem actual959 (r : LabelGraph.Row) (hr : r ∈ rows959) : r ∈ blockRows := by
  rw [src959] at hr
  exact chunk16512 (mem_slice rfl hr)

private theorem src960 : rows960 = (r016512.drop 112).take 15 := by decide +kernel
theorem actual960 (r : LabelGraph.Row) (hr : r ∈ rows960) : r ∈ blockRows := by
  rw [src960] at hr
  exact chunk16512 (mem_slice rfl hr)

private theorem src961 : rows961 = (r016512.drop 127).take 1 ++ (r016640.drop 0).take 14 := by decide +kernel
theorem actual961 (r : LabelGraph.Row) (hr : r ∈ rows961) : r ∈ blockRows := by
  rw [src961] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk16512 (mem_slice rfl h)) (fun h => chunk16640 (mem_slice rfl h))

private theorem src962 : rows962 = (r016640.drop 14).take 11 := by decide +kernel
theorem actual962 (r : LabelGraph.Row) (hr : r ∈ rows962) : r ∈ blockRows := by
  rw [src962] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src963 : rows963 = (r016640.drop 25).take 9 := by decide +kernel
theorem actual963 (r : LabelGraph.Row) (hr : r ∈ rows963) : r ∈ blockRows := by
  rw [src963] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src964 : rows964 = (r016640.drop 34).take 9 := by decide +kernel
theorem actual964 (r : LabelGraph.Row) (hr : r ∈ rows964) : r ∈ blockRows := by
  rw [src964] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src965 : rows965 = (r016640.drop 43).take 9 := by decide +kernel
theorem actual965 (r : LabelGraph.Row) (hr : r ∈ rows965) : r ∈ blockRows := by
  rw [src965] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src966 : rows966 = (r016640.drop 52).take 9 := by decide +kernel
theorem actual966 (r : LabelGraph.Row) (hr : r ∈ rows966) : r ∈ blockRows := by
  rw [src966] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src967 : rows967 = (r016640.drop 61).take 9 := by decide +kernel
theorem actual967 (r : LabelGraph.Row) (hr : r ∈ rows967) : r ∈ blockRows := by
  rw [src967] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src968 : rows968 = (r016640.drop 70).take 9 := by decide +kernel
theorem actual968 (r : LabelGraph.Row) (hr : r ∈ rows968) : r ∈ blockRows := by
  rw [src968] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src969 : rows969 = (r016640.drop 79).take 9 := by decide +kernel
theorem actual969 (r : LabelGraph.Row) (hr : r ∈ rows969) : r ∈ blockRows := by
  rw [src969] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src970 : rows970 = (r016640.drop 88).take 9 := by decide +kernel
theorem actual970 (r : LabelGraph.Row) (hr : r ∈ rows970) : r ∈ blockRows := by
  rw [src970] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src971 : rows971 = (r016640.drop 97).take 9 := by decide +kernel
theorem actual971 (r : LabelGraph.Row) (hr : r ∈ rows971) : r ∈ blockRows := by
  rw [src971] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src972 : rows972 = (r016640.drop 106).take 9 := by decide +kernel
theorem actual972 (r : LabelGraph.Row) (hr : r ∈ rows972) : r ∈ blockRows := by
  rw [src972] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src973 : rows973 = (r016640.drop 115).take 9 := by decide +kernel
theorem actual973 (r : LabelGraph.Row) (hr : r ∈ rows973) : r ∈ blockRows := by
  rw [src973] at hr
  exact chunk16640 (mem_slice rfl hr)

private theorem src974 : rows974 = (r016640.drop 124).take 4 ++ (r016768.drop 0).take 5 := by decide +kernel
theorem actual974 (r : LabelGraph.Row) (hr : r ∈ rows974) : r ∈ blockRows := by
  rw [src974] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk16640 (mem_slice rfl h)) (fun h => chunk16768 (mem_slice rfl h))

private theorem src975 : rows975 = (r016768.drop 5).take 9 := by decide +kernel
theorem actual975 (r : LabelGraph.Row) (hr : r ∈ rows975) : r ∈ blockRows := by
  rw [src975] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src976 : rows976 = (r016768.drop 14).take 9 := by decide +kernel
theorem actual976 (r : LabelGraph.Row) (hr : r ∈ rows976) : r ∈ blockRows := by
  rw [src976] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src2525 : rows2525 = (r038912.drop 111).take 9 := by decide +kernel
theorem actual2525 (r : LabelGraph.Row) (hr : r ∈ rows2525) : r ∈ blockRows := by
  rw [src2525] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2526 : rows2526 = (r038912.drop 120).take 8 ++ (r039040.drop 0).take 1 := by decide +kernel
theorem actual2526 (r : LabelGraph.Row) (hr : r ∈ rows2526) : r ∈ blockRows := by
  rw [src2526] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk38912 (mem_slice rfl h)) (fun h => chunk39040 (mem_slice rfl h))

private theorem src2527 : rows2527 = (r039040.drop 1).take 9 := by decide +kernel
theorem actual2527 (r : LabelGraph.Row) (hr : r ∈ rows2527) : r ∈ blockRows := by
  rw [src2527] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2528 : rows2528 = (r039040.drop 10).take 9 := by decide +kernel
theorem actual2528 (r : LabelGraph.Row) (hr : r ∈ rows2528) : r ∈ blockRows := by
  rw [src2528] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2529 : rows2529 = (r039040.drop 19).take 9 := by decide +kernel
theorem actual2529 (r : LabelGraph.Row) (hr : r ∈ rows2529) : r ∈ blockRows := by
  rw [src2529] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2530 : rows2530 = (r039040.drop 28).take 9 := by decide +kernel
theorem actual2530 (r : LabelGraph.Row) (hr : r ∈ rows2530) : r ∈ blockRows := by
  rw [src2530] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2531 : rows2531 = (r039040.drop 37).take 9 := by decide +kernel
theorem actual2531 (r : LabelGraph.Row) (hr : r ∈ rows2531) : r ∈ blockRows := by
  rw [src2531] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2532 : rows2532 = (r039040.drop 46).take 9 := by decide +kernel
theorem actual2532 (r : LabelGraph.Row) (hr : r ∈ rows2532) : r ∈ blockRows := by
  rw [src2532] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2533 : rows2533 = (r039040.drop 55).take 9 := by decide +kernel
theorem actual2533 (r : LabelGraph.Row) (hr : r ∈ rows2533) : r ∈ blockRows := by
  rw [src2533] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2534 : rows2534 = (r039040.drop 64).take 9 := by decide +kernel
theorem actual2534 (r : LabelGraph.Row) (hr : r ∈ rows2534) : r ∈ blockRows := by
  rw [src2534] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2535 : rows2535 = (r039040.drop 73).take 9 := by decide +kernel
theorem actual2535 (r : LabelGraph.Row) (hr : r ∈ rows2535) : r ∈ blockRows := by
  rw [src2535] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2536 : rows2536 = (r039040.drop 82).take 9 := by decide +kernel
theorem actual2536 (r : LabelGraph.Row) (hr : r ∈ rows2536) : r ∈ blockRows := by
  rw [src2536] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2537 : rows2537 = (r039040.drop 91).take 9 := by decide +kernel
theorem actual2537 (r : LabelGraph.Row) (hr : r ∈ rows2537) : r ∈ blockRows := by
  rw [src2537] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2538 : rows2538 = (r039040.drop 100).take 9 := by decide +kernel
theorem actual2538 (r : LabelGraph.Row) (hr : r ∈ rows2538) : r ∈ blockRows := by
  rw [src2538] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2539 : rows2539 = (r039040.drop 109).take 11 := by decide +kernel
theorem actual2539 (r : LabelGraph.Row) (hr : r ∈ rows2539) : r ∈ blockRows := by
  rw [src2539] at hr
  exact chunk39040 (mem_slice rfl hr)

private theorem src2540 : rows2540 = (r039040.drop 120).take 8 ++ (r039168.drop 0).take 7 := by decide +kernel
theorem actual2540 (r : LabelGraph.Row) (hr : r ∈ rows2540) : r ∈ blockRows := by
  rw [src2540] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk39040 (mem_slice rfl h)) (fun h => chunk39168 (mem_slice rfl h))

private theorem src2541 : rows2541 = (r039168.drop 7).take 15 := by decide +kernel
theorem actual2541 (r : LabelGraph.Row) (hr : r ∈ rows2541) : r ∈ blockRows := by
  rw [src2541] at hr
  exact chunk39168 (mem_slice rfl hr)

private theorem src2542 : rows2542 = (r039168.drop 22).take 15 := by decide +kernel
theorem actual2542 (r : LabelGraph.Row) (hr : r ∈ rows2542) : r ∈ blockRows := by
  rw [src2542] at hr
  exact chunk39168 (mem_slice rfl hr)

private theorem src2543 : rows2543 = (r039168.drop 37).take 15 := by decide +kernel
theorem actual2543 (r : LabelGraph.Row) (hr : r ∈ rows2543) : r ∈ blockRows := by
  rw [src2543] at hr
  exact chunk39168 (mem_slice rfl hr)

private theorem src2544 : rows2544 = (r039168.drop 52).take 10 := by decide +kernel
theorem actual2544 (r : LabelGraph.Row) (hr : r ∈ rows2544) : r ∈ blockRows := by
  rw [src2544] at hr
  exact chunk39168 (mem_slice rfl hr)

private theorem src2545 : rows2545 = (r039168.drop 62).take 15 := by decide +kernel
theorem actual2545 (r : LabelGraph.Row) (hr : r ∈ rows2545) : r ∈ blockRows := by
  rw [src2545] at hr
  exact chunk39168 (mem_slice rfl hr)

private theorem src2546 : rows2546 = (r039168.drop 77).take 15 := by decide +kernel
theorem actual2546 (r : LabelGraph.Row) (hr : r ∈ rows2546) : r ∈ blockRows := by
  rw [src2546] at hr
  exact chunk39168 (mem_slice rfl hr)

private theorem src2547 : rows2547 = (r039168.drop 92).take 15 := by decide +kernel
theorem actual2547 (r : LabelGraph.Row) (hr : r ∈ rows2547) : r ∈ blockRows := by
  rw [src2547] at hr
  exact chunk39168 (mem_slice rfl hr)

private theorem src2548 : rows2548 = (r039168.drop 107).take 15 := by decide +kernel
theorem actual2548 (r : LabelGraph.Row) (hr : r ∈ rows2548) : r ∈ blockRows := by
  rw [src2548] at hr
  exact chunk39168 (mem_slice rfl hr)

private theorem src2549 : rows2549 = (r039168.drop 122).take 6 ++ (r039296.drop 0).take 4 := by decide +kernel
theorem actual2549 (r : LabelGraph.Row) (hr : r ∈ rows2549) : r ∈ blockRows := by
  rw [src2549] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk39168 (mem_slice rfl h)) (fun h => chunk39296 (mem_slice rfl h))

private theorem src2550 : rows2550 = (r039296.drop 4).take 15 := by decide +kernel
theorem actual2550 (r : LabelGraph.Row) (hr : r ∈ rows2550) : r ∈ blockRows := by
  rw [src2550] at hr
  exact chunk39296 (mem_slice rfl hr)

theorem refl951 : ∀ r ∈ rows951, ∃ q ∈ rows2550, MirrorRow r q :=
  reflectRow_reached rows951 rows2550 (by decide +kernel)

theorem refl952 : ∀ r ∈ rows952, ∃ q ∈ rows2549, MirrorRow r q :=
  reflectRow_reached rows952 rows2549 (by decide +kernel)

theorem refl953 : ∀ r ∈ rows953, ∃ q ∈ rows2548, MirrorRow r q :=
  reflectRow_reached rows953 rows2548 (by decide +kernel)

theorem refl954 : ∀ r ∈ rows954, ∃ q ∈ rows2547, MirrorRow r q :=
  reflectRow_reached rows954 rows2547 (by decide +kernel)

theorem refl955 : ∀ r ∈ rows955, ∃ q ∈ rows2546, MirrorRow r q :=
  reflectRow_reached rows955 rows2546 (by decide +kernel)

theorem refl956 : ∀ r ∈ rows956, ∃ q ∈ rows2545, MirrorRow r q :=
  reflectRow_reached rows956 rows2545 (by decide +kernel)

theorem refl957 : ∀ r ∈ rows957, ∃ q ∈ rows2544, MirrorRow r q :=
  reflectRow_reached rows957 rows2544 (by decide +kernel)

theorem refl958 : ∀ r ∈ rows958, ∃ q ∈ rows2543, MirrorRow r q :=
  reflectRow_reached rows958 rows2543 (by decide +kernel)

theorem refl959 : ∀ r ∈ rows959, ∃ q ∈ rows2542, MirrorRow r q :=
  reflectRow_reached rows959 rows2542 (by decide +kernel)

theorem refl960 : ∀ r ∈ rows960, ∃ q ∈ rows2541, MirrorRow r q :=
  reflectRow_reached rows960 rows2541 (by decide +kernel)

theorem refl961 : ∀ r ∈ rows961, ∃ q ∈ rows2540, MirrorRow r q :=
  reflectRow_reached rows961 rows2540 (by decide +kernel)

theorem refl962 : ∀ r ∈ rows962, ∃ q ∈ rows2539, MirrorRow r q :=
  reflectRow_reached rows962 rows2539 (by decide +kernel)

theorem refl963 : ∀ r ∈ rows963, ∃ q ∈ rows2538, MirrorRow r q :=
  reflectRow_reached rows963 rows2538 (by decide +kernel)

theorem refl964 : ∀ r ∈ rows964, ∃ q ∈ rows2537, MirrorRow r q :=
  reflectRow_reached rows964 rows2537 (by decide +kernel)

theorem refl965 : ∀ r ∈ rows965, ∃ q ∈ rows2536, MirrorRow r q :=
  reflectRow_reached rows965 rows2536 (by decide +kernel)

theorem refl966 : ∀ r ∈ rows966, ∃ q ∈ rows2535, MirrorRow r q :=
  reflectRow_reached rows966 rows2535 (by decide +kernel)

theorem refl967 : ∀ r ∈ rows967, ∃ q ∈ rows2534, MirrorRow r q :=
  reflectRow_reached rows967 rows2534 (by decide +kernel)

theorem refl968 : ∀ r ∈ rows968, ∃ q ∈ rows2533, MirrorRow r q :=
  reflectRow_reached rows968 rows2533 (by decide +kernel)

theorem refl969 : ∀ r ∈ rows969, ∃ q ∈ rows2532, MirrorRow r q :=
  reflectRow_reached rows969 rows2532 (by decide +kernel)

theorem refl970 : ∀ r ∈ rows970, ∃ q ∈ rows2531, MirrorRow r q :=
  reflectRow_reached rows970 rows2531 (by decide +kernel)

theorem refl971 : ∀ r ∈ rows971, ∃ q ∈ rows2530, MirrorRow r q :=
  reflectRow_reached rows971 rows2530 (by decide +kernel)

theorem refl972 : ∀ r ∈ rows972, ∃ q ∈ rows2529, MirrorRow r q :=
  reflectRow_reached rows972 rows2529 (by decide +kernel)

theorem refl973 : ∀ r ∈ rows973, ∃ q ∈ rows2528, MirrorRow r q :=
  reflectRow_reached rows973 rows2528 (by decide +kernel)

theorem refl974 : ∀ r ∈ rows974, ∃ q ∈ rows2527, MirrorRow r q :=
  reflectRow_reached rows974 rows2527 (by decide +kernel)

theorem refl975 : ∀ r ∈ rows975, ∃ q ∈ rows2526, MirrorRow r q :=
  reflectRow_reached rows975 rows2526 (by decide +kernel)

theorem refl976 : ∀ r ∈ rows976, ∃ q ∈ rows2525, MirrorRow r q :=
  reflectRow_reached rows976 rows2525 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair951 : RangePair 951 952 :=
  onePair 951 (pair_covered ret_all_complete scope ranks951 linked (by decide +kernel) 951 22 (by decide)
    rows951 rows2550 actual951 actual2550 refl951 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check951))

private theorem pair952 : RangePair 952 953 :=
  onePair 952 (pair_covered ret_all_complete scope ranks952 linked (by decide +kernel) 952 22 (by decide)
    rows952 rows2549 actual952 actual2549 refl952 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check952))

private theorem pair953 : RangePair 953 954 :=
  onePair 953 (pair_covered ret_all_complete scope ranks953 linked (by decide +kernel) 953 22 (by decide)
    rows953 rows2548 actual953 actual2548 refl953 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check953))

private theorem pair954 : RangePair 954 955 :=
  onePair 954 (pair_covered ret_all_complete scope ranks954 linked (by decide +kernel) 954 22 (by decide)
    rows954 rows2547 actual954 actual2547 refl954 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check954))

private theorem pair955 : RangePair 955 956 :=
  onePair 955 (pair_covered ret_all_complete scope ranks955 linked (by decide +kernel) 955 22 (by decide)
    rows955 rows2546 actual955 actual2546 refl955 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check955))

private theorem pair956 : RangePair 956 957 :=
  onePair 956 (pair_covered ret_all_complete scope ranks956 linked (by decide +kernel) 956 22 (by decide)
    rows956 rows2545 actual956 actual2545 refl956 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check956))

private theorem pair957 : RangePair 957 958 :=
  onePair 957 (pair_covered ret_all_complete scope ranks957 linked (by decide +kernel) 957 22 (by decide)
    rows957 rows2544 actual957 actual2544 refl957 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check957))

private theorem pair958 : RangePair 958 959 :=
  onePair 958 (pair_covered ret_all_complete scope ranks958 linked (by decide +kernel) 958 22 (by decide)
    rows958 rows2543 actual958 actual2543 refl958 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check958))

private theorem pair959 : RangePair 959 960 :=
  onePair 959 (pair_covered ret_all_complete scope ranks959 linked (by decide +kernel) 959 22 (by decide)
    rows959 rows2542 actual959 actual2542 refl959 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check959))

private theorem pair960 : RangePair 960 961 :=
  onePair 960 (pair_covered ret_all_complete scope ranks960 linked (by decide +kernel) 960 22 (by decide)
    rows960 rows2541 actual960 actual2541 refl960 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check960))

private theorem pair961 : RangePair 961 962 :=
  onePair 961 (pair_covered ret_all_complete scope ranks961 linked (by decide +kernel) 961 22 (by decide)
    rows961 rows2540 actual961 actual2540 refl961 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check961))

private theorem pair962 : RangePair 962 963 :=
  onePair 962 (pair_covered ret_all_complete scope ranks962 linked (by decide +kernel) 962 22 (by decide)
    rows962 rows2539 actual962 actual2539 refl962 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check962))

private theorem pair963 : RangePair 963 964 :=
  onePair 963 (pair_covered ret_all_complete scope ranks963 linked (by decide +kernel) 963 22 (by decide)
    rows963 rows2538 actual963 actual2538 refl963 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check963))

private theorem pair964 : RangePair 964 965 :=
  onePair 964 (pair_covered ret_all_complete scope ranks964 linked (by decide +kernel) 964 22 (by decide)
    rows964 rows2537 actual964 actual2537 refl964 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check964))

private theorem pair965 : RangePair 965 966 :=
  onePair 965 (pair_covered ret_all_complete scope ranks965 linked (by decide +kernel) 965 22 (by decide)
    rows965 rows2536 actual965 actual2536 refl965 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check965))

private theorem pair966 : RangePair 966 967 :=
  onePair 966 (pair_covered ret_all_complete scope ranks966 linked (by decide +kernel) 966 22 (by decide)
    rows966 rows2535 actual966 actual2535 refl966 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check966))

private theorem pair967 : RangePair 967 968 :=
  onePair 967 (pair_covered ret_all_complete scope ranks967 linked (by decide +kernel) 967 22 (by decide)
    rows967 rows2534 actual967 actual2534 refl967 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check967))

private theorem pair968 : RangePair 968 969 :=
  onePair 968 (pair_covered ret_all_complete scope ranks968 linked (by decide +kernel) 968 22 (by decide)
    rows968 rows2533 actual968 actual2533 refl968 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check968))

private theorem pair969 : RangePair 969 970 :=
  onePair 969 (pair_covered ret_all_complete scope ranks969 linked (by decide +kernel) 969 22 (by decide)
    rows969 rows2532 actual969 actual2532 refl969 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check969))

private theorem pair970 : RangePair 970 971 :=
  onePair 970 (pair_covered ret_all_complete scope ranks970 linked (by decide +kernel) 970 22 (by decide)
    rows970 rows2531 actual970 actual2531 refl970 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check970))

private theorem pair971 : RangePair 971 972 :=
  onePair 971 (pair_covered ret_all_complete scope ranks971 linked (by decide +kernel) 971 22 (by decide)
    rows971 rows2530 actual971 actual2530 refl971 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check971))

private theorem pair972 : RangePair 972 973 :=
  onePair 972 (pair_covered ret_all_complete scope ranks972 linked (by decide +kernel) 972 22 (by decide)
    rows972 rows2529 actual972 actual2529 refl972 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check972))

private theorem pair973 : RangePair 973 974 :=
  onePair 973 (pair_covered ret_all_complete scope ranks973 linked (by decide +kernel) 973 22 (by decide)
    rows973 rows2528 actual973 actual2528 refl973 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check973))

private theorem pair974 : RangePair 974 975 :=
  onePair 974 (pair_covered ret_all_complete scope ranks974 linked (by decide +kernel) 974 22 (by decide)
    rows974 rows2527 actual974 actual2527 refl974 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check974))

private theorem pair975 : RangePair 975 976 :=
  onePair 975 (pair_covered ret_all_complete scope ranks975 linked (by decide +kernel) 975 22 (by decide)
    rows975 rows2526 actual975 actual2526 refl975 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check975))

private theorem pair976 : RangePair 976 977 :=
  onePair 976 (pair_covered ret_all_complete scope ranks976 linked (by decide +kernel) 976 22 (by decide)
    rows976 rows2525 actual976 actual2525 refl976 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check976))

theorem complete : RangePair 951 977 := 
  (joinPair (joinPair (joinPair (joinPair pair951 (joinPair pair952 pair953)) (joinPair pair954 (joinPair pair955 pair956))) (joinPair (joinPair pair957 (joinPair pair958 pair959)) (joinPair (joinPair pair960 pair961) (joinPair pair962 pair963)))) (joinPair (joinPair (joinPair pair964 (joinPair pair965 pair966)) (joinPair pair967 (joinPair pair968 pair969))) (joinPair (joinPair pair970 (joinPair pair971 pair972)) (joinPair (joinPair pair973 pair974) (joinPair pair975 pair976)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0951_0977
