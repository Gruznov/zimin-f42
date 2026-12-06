import Zimin.F42.BlockCatalogue.UpperBlocks.B0931_0951.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0931_0951
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk16128 {r : LabelGraph.Row} (h : r ∈ r016128) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk16256 {r : LabelGraph.Row} (h : r ∈ r016256) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk16384 {r : LabelGraph.Row} (h : r ∈ r016384) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk39296 {r : LabelGraph.Row} (h : r ∈ r039296) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk39424 {r : LabelGraph.Row} (h : r ∈ r039424) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk39552 {r : LabelGraph.Row} (h : r ∈ r039552) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src931 : rows931 = (r016128.drop 94).take 14 := by decide +kernel
theorem actual931 (r : LabelGraph.Row) (hr : r ∈ rows931) : r ∈ blockRows := by
  rw [src931] at hr
  exact chunk16128 (mem_slice rfl hr)

private theorem src932 : rows932 = (r016128.drop 108).take 14 := by decide +kernel
theorem actual932 (r : LabelGraph.Row) (hr : r ∈ rows932) : r ∈ blockRows := by
  rw [src932] at hr
  exact chunk16128 (mem_slice rfl hr)

private theorem src933 : rows933 = (r016128.drop 122).take 6 ++ (r016256.drop 0).take 8 := by decide +kernel
theorem actual933 (r : LabelGraph.Row) (hr : r ∈ rows933) : r ∈ blockRows := by
  rw [src933] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk16128 (mem_slice rfl h)) (fun h => chunk16256 (mem_slice rfl h))

private theorem src934 : rows934 = (r016256.drop 8).take 14 := by decide +kernel
theorem actual934 (r : LabelGraph.Row) (hr : r ∈ rows934) : r ∈ blockRows := by
  rw [src934] at hr
  exact chunk16256 (mem_slice rfl hr)

private theorem src935 : rows935 = (r016256.drop 22).take 14 := by decide +kernel
theorem actual935 (r : LabelGraph.Row) (hr : r ∈ rows935) : r ∈ blockRows := by
  rw [src935] at hr
  exact chunk16256 (mem_slice rfl hr)

private theorem src936 : rows936 = (r016256.drop 36).take 14 := by decide +kernel
theorem actual936 (r : LabelGraph.Row) (hr : r ∈ rows936) : r ∈ blockRows := by
  rw [src936] at hr
  exact chunk16256 (mem_slice rfl hr)

private theorem src937 : rows937 = (r016256.drop 50).take 14 := by decide +kernel
theorem actual937 (r : LabelGraph.Row) (hr : r ∈ rows937) : r ∈ blockRows := by
  rw [src937] at hr
  exact chunk16256 (mem_slice rfl hr)

private theorem src938 : rows938 = (r016256.drop 64).take 14 := by decide +kernel
theorem actual938 (r : LabelGraph.Row) (hr : r ∈ rows938) : r ∈ blockRows := by
  rw [src938] at hr
  exact chunk16256 (mem_slice rfl hr)

private theorem src939 : rows939 = (r016256.drop 78).take 14 := by decide +kernel
theorem actual939 (r : LabelGraph.Row) (hr : r ∈ rows939) : r ∈ blockRows := by
  rw [src939] at hr
  exact chunk16256 (mem_slice rfl hr)

private theorem src940 : rows940 = (r016256.drop 92).take 14 := by decide +kernel
theorem actual940 (r : LabelGraph.Row) (hr : r ∈ rows940) : r ∈ blockRows := by
  rw [src940] at hr
  exact chunk16256 (mem_slice rfl hr)

private theorem src941 : rows941 = (r016256.drop 106).take 12 := by decide +kernel
theorem actual941 (r : LabelGraph.Row) (hr : r ∈ rows941) : r ∈ blockRows := by
  rw [src941] at hr
  exact chunk16256 (mem_slice rfl hr)

private theorem src942 : rows942 = (r016256.drop 118).take 10 := by decide +kernel
theorem actual942 (r : LabelGraph.Row) (hr : r ∈ rows942) : r ∈ blockRows := by
  rw [src942] at hr
  exact chunk16256 (mem_slice rfl hr)

private theorem src943 : rows943 = (r016384.drop 0).take 15 := by decide +kernel
theorem actual943 (r : LabelGraph.Row) (hr : r ∈ rows943) : r ∈ blockRows := by
  rw [src943] at hr
  exact chunk16384 (mem_slice rfl hr)

private theorem src944 : rows944 = (r016384.drop 15).take 15 := by decide +kernel
theorem actual944 (r : LabelGraph.Row) (hr : r ∈ rows944) : r ∈ blockRows := by
  rw [src944] at hr
  exact chunk16384 (mem_slice rfl hr)

private theorem src945 : rows945 = (r016384.drop 30).take 15 := by decide +kernel
theorem actual945 (r : LabelGraph.Row) (hr : r ∈ rows945) : r ∈ blockRows := by
  rw [src945] at hr
  exact chunk16384 (mem_slice rfl hr)

private theorem src946 : rows946 = (r016384.drop 45).take 15 := by decide +kernel
theorem actual946 (r : LabelGraph.Row) (hr : r ∈ rows946) : r ∈ blockRows := by
  rw [src946] at hr
  exact chunk16384 (mem_slice rfl hr)

private theorem src947 : rows947 = (r016384.drop 60).take 10 := by decide +kernel
theorem actual947 (r : LabelGraph.Row) (hr : r ∈ rows947) : r ∈ blockRows := by
  rw [src947] at hr
  exact chunk16384 (mem_slice rfl hr)

private theorem src948 : rows948 = (r016384.drop 70).take 15 := by decide +kernel
theorem actual948 (r : LabelGraph.Row) (hr : r ∈ rows948) : r ∈ blockRows := by
  rw [src948] at hr
  exact chunk16384 (mem_slice rfl hr)

private theorem src949 : rows949 = (r016384.drop 85).take 15 := by decide +kernel
theorem actual949 (r : LabelGraph.Row) (hr : r ∈ rows949) : r ∈ blockRows := by
  rw [src949] at hr
  exact chunk16384 (mem_slice rfl hr)

private theorem src950 : rows950 = (r016384.drop 100).take 15 := by decide +kernel
theorem actual950 (r : LabelGraph.Row) (hr : r ∈ rows950) : r ∈ blockRows := by
  rw [src950] at hr
  exact chunk16384 (mem_slice rfl hr)

private theorem src2551 : rows2551 = (r039296.drop 19).take 15 := by decide +kernel
theorem actual2551 (r : LabelGraph.Row) (hr : r ∈ rows2551) : r ∈ blockRows := by
  rw [src2551] at hr
  exact chunk39296 (mem_slice rfl hr)

private theorem src2552 : rows2552 = (r039296.drop 34).take 15 := by decide +kernel
theorem actual2552 (r : LabelGraph.Row) (hr : r ∈ rows2552) : r ∈ blockRows := by
  rw [src2552] at hr
  exact chunk39296 (mem_slice rfl hr)

private theorem src2553 : rows2553 = (r039296.drop 49).take 15 := by decide +kernel
theorem actual2553 (r : LabelGraph.Row) (hr : r ∈ rows2553) : r ∈ blockRows := by
  rw [src2553] at hr
  exact chunk39296 (mem_slice rfl hr)

private theorem src2554 : rows2554 = (r039296.drop 64).take 10 := by decide +kernel
theorem actual2554 (r : LabelGraph.Row) (hr : r ∈ rows2554) : r ∈ blockRows := by
  rw [src2554] at hr
  exact chunk39296 (mem_slice rfl hr)

private theorem src2555 : rows2555 = (r039296.drop 74).take 15 := by decide +kernel
theorem actual2555 (r : LabelGraph.Row) (hr : r ∈ rows2555) : r ∈ blockRows := by
  rw [src2555] at hr
  exact chunk39296 (mem_slice rfl hr)

private theorem src2556 : rows2556 = (r039296.drop 89).take 15 := by decide +kernel
theorem actual2556 (r : LabelGraph.Row) (hr : r ∈ rows2556) : r ∈ blockRows := by
  rw [src2556] at hr
  exact chunk39296 (mem_slice rfl hr)

private theorem src2557 : rows2557 = (r039296.drop 104).take 15 := by decide +kernel
theorem actual2557 (r : LabelGraph.Row) (hr : r ∈ rows2557) : r ∈ blockRows := by
  rw [src2557] at hr
  exact chunk39296 (mem_slice rfl hr)

private theorem src2558 : rows2558 = (r039296.drop 119).take 9 ++ (r039424.drop 0).take 6 := by decide +kernel
theorem actual2558 (r : LabelGraph.Row) (hr : r ∈ rows2558) : r ∈ blockRows := by
  rw [src2558] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk39296 (mem_slice rfl h)) (fun h => chunk39424 (mem_slice rfl h))

private theorem src2559 : rows2559 = (r039424.drop 6).take 10 := by decide +kernel
theorem actual2559 (r : LabelGraph.Row) (hr : r ∈ rows2559) : r ∈ blockRows := by
  rw [src2559] at hr
  exact chunk39424 (mem_slice rfl hr)

private theorem src2560 : rows2560 = (r039424.drop 16).take 12 := by decide +kernel
theorem actual2560 (r : LabelGraph.Row) (hr : r ∈ rows2560) : r ∈ blockRows := by
  rw [src2560] at hr
  exact chunk39424 (mem_slice rfl hr)

private theorem src2561 : rows2561 = (r039424.drop 28).take 14 := by decide +kernel
theorem actual2561 (r : LabelGraph.Row) (hr : r ∈ rows2561) : r ∈ blockRows := by
  rw [src2561] at hr
  exact chunk39424 (mem_slice rfl hr)

private theorem src2562 : rows2562 = (r039424.drop 42).take 14 := by decide +kernel
theorem actual2562 (r : LabelGraph.Row) (hr : r ∈ rows2562) : r ∈ blockRows := by
  rw [src2562] at hr
  exact chunk39424 (mem_slice rfl hr)

private theorem src2563 : rows2563 = (r039424.drop 56).take 14 := by decide +kernel
theorem actual2563 (r : LabelGraph.Row) (hr : r ∈ rows2563) : r ∈ blockRows := by
  rw [src2563] at hr
  exact chunk39424 (mem_slice rfl hr)

private theorem src2564 : rows2564 = (r039424.drop 70).take 14 := by decide +kernel
theorem actual2564 (r : LabelGraph.Row) (hr : r ∈ rows2564) : r ∈ blockRows := by
  rw [src2564] at hr
  exact chunk39424 (mem_slice rfl hr)

private theorem src2565 : rows2565 = (r039424.drop 84).take 14 := by decide +kernel
theorem actual2565 (r : LabelGraph.Row) (hr : r ∈ rows2565) : r ∈ blockRows := by
  rw [src2565] at hr
  exact chunk39424 (mem_slice rfl hr)

private theorem src2566 : rows2566 = (r039424.drop 98).take 14 := by decide +kernel
theorem actual2566 (r : LabelGraph.Row) (hr : r ∈ rows2566) : r ∈ blockRows := by
  rw [src2566] at hr
  exact chunk39424 (mem_slice rfl hr)

private theorem src2567 : rows2567 = (r039424.drop 112).take 14 := by decide +kernel
theorem actual2567 (r : LabelGraph.Row) (hr : r ∈ rows2567) : r ∈ blockRows := by
  rw [src2567] at hr
  exact chunk39424 (mem_slice rfl hr)

private theorem src2568 : rows2568 = (r039424.drop 126).take 2 ++ (r039552.drop 0).take 12 := by decide +kernel
theorem actual2568 (r : LabelGraph.Row) (hr : r ∈ rows2568) : r ∈ blockRows := by
  rw [src2568] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk39424 (mem_slice rfl h)) (fun h => chunk39552 (mem_slice rfl h))

private theorem src2569 : rows2569 = (r039552.drop 12).take 14 := by decide +kernel
theorem actual2569 (r : LabelGraph.Row) (hr : r ∈ rows2569) : r ∈ blockRows := by
  rw [src2569] at hr
  exact chunk39552 (mem_slice rfl hr)

private theorem src2570 : rows2570 = (r039552.drop 26).take 14 := by decide +kernel
theorem actual2570 (r : LabelGraph.Row) (hr : r ∈ rows2570) : r ∈ blockRows := by
  rw [src2570] at hr
  exact chunk39552 (mem_slice rfl hr)

theorem refl931 : ∀ r ∈ rows931, ∃ q ∈ rows2570, MirrorRow r q :=
  reflectRow_reached rows931 rows2570 (by decide +kernel)

theorem refl932 : ∀ r ∈ rows932, ∃ q ∈ rows2569, MirrorRow r q :=
  reflectRow_reached rows932 rows2569 (by decide +kernel)

theorem refl933 : ∀ r ∈ rows933, ∃ q ∈ rows2568, MirrorRow r q :=
  reflectRow_reached rows933 rows2568 (by decide +kernel)

theorem refl934 : ∀ r ∈ rows934, ∃ q ∈ rows2567, MirrorRow r q :=
  reflectRow_reached rows934 rows2567 (by decide +kernel)

theorem refl935 : ∀ r ∈ rows935, ∃ q ∈ rows2566, MirrorRow r q :=
  reflectRow_reached rows935 rows2566 (by decide +kernel)

theorem refl936 : ∀ r ∈ rows936, ∃ q ∈ rows2565, MirrorRow r q :=
  reflectRow_reached rows936 rows2565 (by decide +kernel)

theorem refl937 : ∀ r ∈ rows937, ∃ q ∈ rows2564, MirrorRow r q :=
  reflectRow_reached rows937 rows2564 (by decide +kernel)

theorem refl938 : ∀ r ∈ rows938, ∃ q ∈ rows2563, MirrorRow r q :=
  reflectRow_reached rows938 rows2563 (by decide +kernel)

theorem refl939 : ∀ r ∈ rows939, ∃ q ∈ rows2562, MirrorRow r q :=
  reflectRow_reached rows939 rows2562 (by decide +kernel)

theorem refl940 : ∀ r ∈ rows940, ∃ q ∈ rows2561, MirrorRow r q :=
  reflectRow_reached rows940 rows2561 (by decide +kernel)

theorem refl941 : ∀ r ∈ rows941, ∃ q ∈ rows2560, MirrorRow r q :=
  reflectRow_reached rows941 rows2560 (by decide +kernel)

theorem refl942 : ∀ r ∈ rows942, ∃ q ∈ rows2559, MirrorRow r q :=
  reflectRow_reached rows942 rows2559 (by decide +kernel)

theorem refl943 : ∀ r ∈ rows943, ∃ q ∈ rows2558, MirrorRow r q :=
  reflectRow_reached rows943 rows2558 (by decide +kernel)

theorem refl944 : ∀ r ∈ rows944, ∃ q ∈ rows2557, MirrorRow r q :=
  reflectRow_reached rows944 rows2557 (by decide +kernel)

theorem refl945 : ∀ r ∈ rows945, ∃ q ∈ rows2556, MirrorRow r q :=
  reflectRow_reached rows945 rows2556 (by decide +kernel)

theorem refl946 : ∀ r ∈ rows946, ∃ q ∈ rows2555, MirrorRow r q :=
  reflectRow_reached rows946 rows2555 (by decide +kernel)

theorem refl947 : ∀ r ∈ rows947, ∃ q ∈ rows2554, MirrorRow r q :=
  reflectRow_reached rows947 rows2554 (by decide +kernel)

theorem refl948 : ∀ r ∈ rows948, ∃ q ∈ rows2553, MirrorRow r q :=
  reflectRow_reached rows948 rows2553 (by decide +kernel)

theorem refl949 : ∀ r ∈ rows949, ∃ q ∈ rows2552, MirrorRow r q :=
  reflectRow_reached rows949 rows2552 (by decide +kernel)

theorem refl950 : ∀ r ∈ rows950, ∃ q ∈ rows2551, MirrorRow r q :=
  reflectRow_reached rows950 rows2551 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair931 : RangePair 931 932 :=
  onePair 931 (pair_covered ret_all_complete scope ranks931 linked (by decide +kernel) 931 22 (by decide)
    rows931 rows2570 actual931 actual2570 refl931 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check931))

private theorem pair932 : RangePair 932 933 :=
  onePair 932 (pair_covered ret_all_complete scope ranks932 linked (by decide +kernel) 932 22 (by decide)
    rows932 rows2569 actual932 actual2569 refl932 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check932))

private theorem pair933 : RangePair 933 934 :=
  onePair 933 (pair_covered ret_all_complete scope ranks933 linked (by decide +kernel) 933 22 (by decide)
    rows933 rows2568 actual933 actual2568 refl933 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check933))

private theorem pair934 : RangePair 934 935 :=
  onePair 934 (pair_covered ret_all_complete scope ranks934 linked (by decide +kernel) 934 22 (by decide)
    rows934 rows2567 actual934 actual2567 refl934 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check934))

private theorem pair935 : RangePair 935 936 :=
  onePair 935 (pair_covered ret_all_complete scope ranks935 linked (by decide +kernel) 935 22 (by decide)
    rows935 rows2566 actual935 actual2566 refl935 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check935))

private theorem pair936 : RangePair 936 937 :=
  onePair 936 (pair_covered ret_all_complete scope ranks936 linked (by decide +kernel) 936 22 (by decide)
    rows936 rows2565 actual936 actual2565 refl936 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check936))

private theorem pair937 : RangePair 937 938 :=
  onePair 937 (pair_covered ret_all_complete scope ranks937 linked (by decide +kernel) 937 22 (by decide)
    rows937 rows2564 actual937 actual2564 refl937 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check937))

private theorem pair938 : RangePair 938 939 :=
  onePair 938 (pair_covered ret_all_complete scope ranks938 linked (by decide +kernel) 938 22 (by decide)
    rows938 rows2563 actual938 actual2563 refl938 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check938))

private theorem pair939 : RangePair 939 940 :=
  onePair 939 (pair_covered ret_all_complete scope ranks939 linked (by decide +kernel) 939 22 (by decide)
    rows939 rows2562 actual939 actual2562 refl939 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check939))

private theorem pair940 : RangePair 940 941 :=
  onePair 940 (pair_covered ret_all_complete scope ranks940 linked (by decide +kernel) 940 22 (by decide)
    rows940 rows2561 actual940 actual2561 refl940 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check940))

private theorem pair941 : RangePair 941 942 :=
  onePair 941 (pair_covered ret_all_complete scope ranks941 linked (by decide +kernel) 941 22 (by decide)
    rows941 rows2560 actual941 actual2560 refl941 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check941))

private theorem pair942 : RangePair 942 943 :=
  onePair 942 (pair_covered ret_all_complete scope ranks942 linked (by decide +kernel) 942 22 (by decide)
    rows942 rows2559 actual942 actual2559 refl942 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check942))

private theorem pair943 : RangePair 943 944 :=
  onePair 943 (pair_covered ret_all_complete scope ranks943 linked (by decide +kernel) 943 22 (by decide)
    rows943 rows2558 actual943 actual2558 refl943 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check943))

private theorem pair944 : RangePair 944 945 :=
  onePair 944 (pair_covered ret_all_complete scope ranks944 linked (by decide +kernel) 944 22 (by decide)
    rows944 rows2557 actual944 actual2557 refl944 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check944))

private theorem pair945 : RangePair 945 946 :=
  onePair 945 (pair_covered ret_all_complete scope ranks945 linked (by decide +kernel) 945 22 (by decide)
    rows945 rows2556 actual945 actual2556 refl945 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check945))

private theorem pair946 : RangePair 946 947 :=
  onePair 946 (pair_covered ret_all_complete scope ranks946 linked (by decide +kernel) 946 22 (by decide)
    rows946 rows2555 actual946 actual2555 refl946 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check946))

private theorem pair947 : RangePair 947 948 :=
  onePair 947 (pair_covered ret_all_complete scope ranks947 linked (by decide +kernel) 947 22 (by decide)
    rows947 rows2554 actual947 actual2554 refl947 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check947))

private theorem pair948 : RangePair 948 949 :=
  onePair 948 (pair_covered ret_all_complete scope ranks948 linked (by decide +kernel) 948 22 (by decide)
    rows948 rows2553 actual948 actual2553 refl948 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check948))

private theorem pair949 : RangePair 949 950 :=
  onePair 949 (pair_covered ret_all_complete scope ranks949 linked (by decide +kernel) 949 22 (by decide)
    rows949 rows2552 actual949 actual2552 refl949 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check949))

private theorem pair950 : RangePair 950 951 :=
  onePair 950 (pair_covered ret_all_complete scope ranks950 linked (by decide +kernel) 950 22 (by decide)
    rows950 rows2551 actual950 actual2551 refl950 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check950))

theorem complete : RangePair 931 951 := 
  (joinPair (joinPair (joinPair (joinPair pair931 pair932) (joinPair pair933 (joinPair pair934 pair935))) (joinPair (joinPair pair936 pair937) (joinPair pair938 (joinPair pair939 pair940)))) (joinPair (joinPair (joinPair pair941 pair942) (joinPair pair943 (joinPair pair944 pair945))) (joinPair (joinPair pair946 pair947) (joinPair pair948 (joinPair pair949 pair950)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0931_0951
