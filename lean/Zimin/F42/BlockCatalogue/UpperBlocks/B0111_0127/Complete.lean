import Zimin.F42.BlockCatalogue.UpperBlocks.B0111_0127.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0111_0127
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk2304 {r : LabelGraph.Row} (h : r ∈ r002304) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk2432 {r : LabelGraph.Row} (h : r ∈ r002432) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk2560 {r : LabelGraph.Row} (h : r ∈ r002560) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk53120 {r : LabelGraph.Row} (h : r ∈ r053120) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk53248 {r : LabelGraph.Row} (h : r ∈ r053248) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk53376 {r : LabelGraph.Row} (h : r ∈ r053376) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem src111 : rows111 = (r002304.drop 31).take 25 := by decide +kernel
theorem actual111 (r : LabelGraph.Row) (hr : r ∈ rows111) : r ∈ blockRows := by
  rw [src111] at hr
  exact chunk2304 (mem_slice rfl hr)

private theorem src112 : rows112 = (r002304.drop 56).take 25 := by decide +kernel
theorem actual112 (r : LabelGraph.Row) (hr : r ∈ rows112) : r ∈ blockRows := by
  rw [src112] at hr
  exact chunk2304 (mem_slice rfl hr)

private theorem src113 : rows113 = (r002304.drop 81).take 25 := by decide +kernel
theorem actual113 (r : LabelGraph.Row) (hr : r ∈ rows113) : r ∈ blockRows := by
  rw [src113] at hr
  exact chunk2304 (mem_slice rfl hr)

private theorem src114 : rows114 = (r002304.drop 106).take 17 := by decide +kernel
theorem actual114 (r : LabelGraph.Row) (hr : r ∈ rows114) : r ∈ blockRows := by
  rw [src114] at hr
  exact chunk2304 (mem_slice rfl hr)

private theorem src115 : rows115 = (r002304.drop 123).take 5 ++ (r002432.drop 0).take 12 := by decide +kernel
theorem actual115 (r : LabelGraph.Row) (hr : r ∈ rows115) : r ∈ blockRows := by
  rw [src115] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk2304 (mem_slice rfl h)) (fun h => chunk2432 (mem_slice rfl h))

private theorem src116 : rows116 = (r002432.drop 12).take 17 := by decide +kernel
theorem actual116 (r : LabelGraph.Row) (hr : r ∈ rows116) : r ∈ blockRows := by
  rw [src116] at hr
  exact chunk2432 (mem_slice rfl hr)

private theorem src117 : rows117 = (r002432.drop 29).take 17 := by decide +kernel
theorem actual117 (r : LabelGraph.Row) (hr : r ∈ rows117) : r ∈ blockRows := by
  rw [src117] at hr
  exact chunk2432 (mem_slice rfl hr)

private theorem src118 : rows118 = (r002432.drop 46).take 17 := by decide +kernel
theorem actual118 (r : LabelGraph.Row) (hr : r ∈ rows118) : r ∈ blockRows := by
  rw [src118] at hr
  exact chunk2432 (mem_slice rfl hr)

private theorem src119 : rows119 = (r002432.drop 63).take 25 := by decide +kernel
theorem actual119 (r : LabelGraph.Row) (hr : r ∈ rows119) : r ∈ blockRows := by
  rw [src119] at hr
  exact chunk2432 (mem_slice rfl hr)

private theorem src120 : rows120 = (r002432.drop 88).take 25 := by decide +kernel
theorem actual120 (r : LabelGraph.Row) (hr : r ∈ rows120) : r ∈ blockRows := by
  rw [src120] at hr
  exact chunk2432 (mem_slice rfl hr)

private theorem src121 : rows121 = (r002432.drop 113).take 15 ++ (r002560.drop 0).take 2 := by decide +kernel
theorem actual121 (r : LabelGraph.Row) (hr : r ∈ rows121) : r ∈ blockRows := by
  rw [src121] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk2432 (mem_slice rfl h)) (fun h => chunk2560 (mem_slice rfl h))

private theorem src122 : rows122 = (r002560.drop 2).take 25 := by decide +kernel
theorem actual122 (r : LabelGraph.Row) (hr : r ∈ rows122) : r ∈ blockRows := by
  rw [src122] at hr
  exact chunk2560 (mem_slice rfl hr)

private theorem src123 : rows123 = (r002560.drop 27).take 25 := by decide +kernel
theorem actual123 (r : LabelGraph.Row) (hr : r ∈ rows123) : r ∈ blockRows := by
  rw [src123] at hr
  exact chunk2560 (mem_slice rfl hr)

private theorem src124 : rows124 = (r002560.drop 52).take 17 := by decide +kernel
theorem actual124 (r : LabelGraph.Row) (hr : r ∈ rows124) : r ∈ blockRows := by
  rw [src124] at hr
  exact chunk2560 (mem_slice rfl hr)

private theorem src125 : rows125 = (r002560.drop 69).take 25 := by decide +kernel
theorem actual125 (r : LabelGraph.Row) (hr : r ∈ rows125) : r ∈ blockRows := by
  rw [src125] at hr
  exact chunk2560 (mem_slice rfl hr)

private theorem src126 : rows126 = (r002560.drop 94).take 25 := by decide +kernel
theorem actual126 (r : LabelGraph.Row) (hr : r ∈ rows126) : r ∈ blockRows := by
  rw [src126] at hr
  exact chunk2560 (mem_slice rfl hr)

private theorem src3375 : rows3375 = (r053120.drop 15).take 25 := by decide +kernel
theorem actual3375 (r : LabelGraph.Row) (hr : r ∈ rows3375) : r ∈ blockRows := by
  rw [src3375] at hr
  exact chunk53120 (mem_slice rfl hr)

private theorem src3376 : rows3376 = (r053120.drop 40).take 25 := by decide +kernel
theorem actual3376 (r : LabelGraph.Row) (hr : r ∈ rows3376) : r ∈ blockRows := by
  rw [src3376] at hr
  exact chunk53120 (mem_slice rfl hr)

private theorem src3377 : rows3377 = (r053120.drop 65).take 17 := by decide +kernel
theorem actual3377 (r : LabelGraph.Row) (hr : r ∈ rows3377) : r ∈ blockRows := by
  rw [src3377] at hr
  exact chunk53120 (mem_slice rfl hr)

private theorem src3378 : rows3378 = (r053120.drop 82).take 25 := by decide +kernel
theorem actual3378 (r : LabelGraph.Row) (hr : r ∈ rows3378) : r ∈ blockRows := by
  rw [src3378] at hr
  exact chunk53120 (mem_slice rfl hr)

private theorem src3379 : rows3379 = (r053120.drop 107).take 21 ++ (r053248.drop 0).take 4 := by decide +kernel
theorem actual3379 (r : LabelGraph.Row) (hr : r ∈ rows3379) : r ∈ blockRows := by
  rw [src3379] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk53120 (mem_slice rfl h)) (fun h => chunk53248 (mem_slice rfl h))

private theorem src3380 : rows3380 = (r053248.drop 4).take 17 := by decide +kernel
theorem actual3380 (r : LabelGraph.Row) (hr : r ∈ rows3380) : r ∈ blockRows := by
  rw [src3380] at hr
  exact chunk53248 (mem_slice rfl hr)

private theorem src3381 : rows3381 = (r053248.drop 21).take 25 := by decide +kernel
theorem actual3381 (r : LabelGraph.Row) (hr : r ∈ rows3381) : r ∈ blockRows := by
  rw [src3381] at hr
  exact chunk53248 (mem_slice rfl hr)

private theorem src3382 : rows3382 = (r053248.drop 46).take 25 := by decide +kernel
theorem actual3382 (r : LabelGraph.Row) (hr : r ∈ rows3382) : r ∈ blockRows := by
  rw [src3382] at hr
  exact chunk53248 (mem_slice rfl hr)

private theorem src3383 : rows3383 = (r053248.drop 71).take 17 := by decide +kernel
theorem actual3383 (r : LabelGraph.Row) (hr : r ∈ rows3383) : r ∈ blockRows := by
  rw [src3383] at hr
  exact chunk53248 (mem_slice rfl hr)

private theorem src3384 : rows3384 = (r053248.drop 88).take 17 := by decide +kernel
theorem actual3384 (r : LabelGraph.Row) (hr : r ∈ rows3384) : r ∈ blockRows := by
  rw [src3384] at hr
  exact chunk53248 (mem_slice rfl hr)

private theorem src3385 : rows3385 = (r053248.drop 105).take 17 := by decide +kernel
theorem actual3385 (r : LabelGraph.Row) (hr : r ∈ rows3385) : r ∈ blockRows := by
  rw [src3385] at hr
  exact chunk53248 (mem_slice rfl hr)

private theorem src3386 : rows3386 = (r053248.drop 122).take 6 ++ (r053376.drop 0).take 11 := by decide +kernel
theorem actual3386 (r : LabelGraph.Row) (hr : r ∈ rows3386) : r ∈ blockRows := by
  rw [src3386] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk53248 (mem_slice rfl h)) (fun h => chunk53376 (mem_slice rfl h))

private theorem src3387 : rows3387 = (r053376.drop 11).take 17 := by decide +kernel
theorem actual3387 (r : LabelGraph.Row) (hr : r ∈ rows3387) : r ∈ blockRows := by
  rw [src3387] at hr
  exact chunk53376 (mem_slice rfl hr)

private theorem src3388 : rows3388 = (r053376.drop 28).take 25 := by decide +kernel
theorem actual3388 (r : LabelGraph.Row) (hr : r ∈ rows3388) : r ∈ blockRows := by
  rw [src3388] at hr
  exact chunk53376 (mem_slice rfl hr)

private theorem src3389 : rows3389 = (r053376.drop 53).take 25 := by decide +kernel
theorem actual3389 (r : LabelGraph.Row) (hr : r ∈ rows3389) : r ∈ blockRows := by
  rw [src3389] at hr
  exact chunk53376 (mem_slice rfl hr)

private theorem src3390 : rows3390 = (r053376.drop 78).take 25 := by decide +kernel
theorem actual3390 (r : LabelGraph.Row) (hr : r ∈ rows3390) : r ∈ blockRows := by
  rw [src3390] at hr
  exact chunk53376 (mem_slice rfl hr)

theorem refl111 : ∀ r ∈ rows111, ∃ q ∈ rows3390, MirrorRow r q :=
  reflectRow_reached rows111 rows3390 (by decide +kernel)

theorem refl112 : ∀ r ∈ rows112, ∃ q ∈ rows3389, MirrorRow r q :=
  reflectRow_reached rows112 rows3389 (by decide +kernel)

theorem refl113 : ∀ r ∈ rows113, ∃ q ∈ rows3388, MirrorRow r q :=
  reflectRow_reached rows113 rows3388 (by decide +kernel)

theorem refl114 : ∀ r ∈ rows114, ∃ q ∈ rows3387, MirrorRow r q :=
  reflectRow_reached rows114 rows3387 (by decide +kernel)

theorem refl115 : ∀ r ∈ rows115, ∃ q ∈ rows3386, MirrorRow r q :=
  reflectRow_reached rows115 rows3386 (by decide +kernel)

theorem refl116 : ∀ r ∈ rows116, ∃ q ∈ rows3385, MirrorRow r q :=
  reflectRow_reached rows116 rows3385 (by decide +kernel)

theorem refl117 : ∀ r ∈ rows117, ∃ q ∈ rows3384, MirrorRow r q :=
  reflectRow_reached rows117 rows3384 (by decide +kernel)

theorem refl118 : ∀ r ∈ rows118, ∃ q ∈ rows3383, MirrorRow r q :=
  reflectRow_reached rows118 rows3383 (by decide +kernel)

theorem refl119 : ∀ r ∈ rows119, ∃ q ∈ rows3382, MirrorRow r q :=
  reflectRow_reached rows119 rows3382 (by decide +kernel)

theorem refl120 : ∀ r ∈ rows120, ∃ q ∈ rows3381, MirrorRow r q :=
  reflectRow_reached rows120 rows3381 (by decide +kernel)

theorem refl121 : ∀ r ∈ rows121, ∃ q ∈ rows3380, MirrorRow r q :=
  reflectRow_reached rows121 rows3380 (by decide +kernel)

theorem refl122 : ∀ r ∈ rows122, ∃ q ∈ rows3379, MirrorRow r q :=
  reflectRow_reached rows122 rows3379 (by decide +kernel)

theorem refl123 : ∀ r ∈ rows123, ∃ q ∈ rows3378, MirrorRow r q :=
  reflectRow_reached rows123 rows3378 (by decide +kernel)

theorem refl124 : ∀ r ∈ rows124, ∃ q ∈ rows3377, MirrorRow r q :=
  reflectRow_reached rows124 rows3377 (by decide +kernel)

theorem refl125 : ∀ r ∈ rows125, ∃ q ∈ rows3376, MirrorRow r q :=
  reflectRow_reached rows125 rows3376 (by decide +kernel)

theorem refl126 : ∀ r ∈ rows126, ∃ q ∈ rows3375, MirrorRow r q :=
  reflectRow_reached rows126 rows3375 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair111 : RangePair 111 112 :=
  onePair 111 (pair_covered ret_all_complete scope ranks111 linked (by decide +kernel) 111 22 (by decide)
    rows111 rows3390 actual111 actual3390 refl111 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check111))

private theorem pair112 : RangePair 112 113 :=
  onePair 112 (pair_covered ret_all_complete scope ranks112 linked (by decide +kernel) 112 22 (by decide)
    rows112 rows3389 actual112 actual3389 refl112 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check112))

private theorem pair113 : RangePair 113 114 :=
  onePair 113 (pair_covered ret_all_complete scope ranks113 linked (by decide +kernel) 113 22 (by decide)
    rows113 rows3388 actual113 actual3388 refl113 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check113))

private theorem pair114 : RangePair 114 115 :=
  onePair 114 (pair_covered ret_all_complete scope ranks114 linked (by decide +kernel) 114 22 (by decide)
    rows114 rows3387 actual114 actual3387 refl114 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check114))

private theorem pair115 : RangePair 115 116 :=
  onePair 115 (pair_covered ret_all_complete scope ranks115 linked (by decide +kernel) 115 22 (by decide)
    rows115 rows3386 actual115 actual3386 refl115 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check115))

private theorem pair116 : RangePair 116 117 :=
  onePair 116 (pair_covered ret_all_complete scope ranks116 linked (by decide +kernel) 116 22 (by decide)
    rows116 rows3385 actual116 actual3385 refl116 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check116))

private theorem pair117 : RangePair 117 118 :=
  onePair 117 (pair_covered ret_all_complete scope ranks117 linked (by decide +kernel) 117 22 (by decide)
    rows117 rows3384 actual117 actual3384 refl117 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check117))

private theorem pair118 : RangePair 118 119 :=
  onePair 118 (pair_covered ret_all_complete scope ranks118 linked (by decide +kernel) 118 22 (by decide)
    rows118 rows3383 actual118 actual3383 refl118 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check118))

private theorem pair119 : RangePair 119 120 :=
  onePair 119 (pair_covered ret_all_complete scope ranks119 linked (by decide +kernel) 119 22 (by decide)
    rows119 rows3382 actual119 actual3382 refl119 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check119))

private theorem pair120 : RangePair 120 121 :=
  onePair 120 (pair_covered ret_all_complete scope ranks120 linked (by decide +kernel) 120 22 (by decide)
    rows120 rows3381 actual120 actual3381 refl120 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check120))

private theorem pair121 : RangePair 121 122 :=
  onePair 121 (pair_covered ret_all_complete scope ranks121 linked (by decide +kernel) 121 22 (by decide)
    rows121 rows3380 actual121 actual3380 refl121 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check121))

private theorem pair122 : RangePair 122 123 :=
  onePair 122 (pair_covered ret_all_complete scope ranks122 linked (by decide +kernel) 122 22 (by decide)
    rows122 rows3379 actual122 actual3379 refl122 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check122))

private theorem pair123 : RangePair 123 124 :=
  onePair 123 (pair_covered ret_all_complete scope ranks123 linked (by decide +kernel) 123 22 (by decide)
    rows123 rows3378 actual123 actual3378 refl123 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check123))

private theorem pair124 : RangePair 124 125 :=
  onePair 124 (pair_covered ret_all_complete scope ranks124 linked (by decide +kernel) 124 22 (by decide)
    rows124 rows3377 actual124 actual3377 refl124 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check124))

private theorem pair125 : RangePair 125 126 :=
  onePair 125 (pair_covered ret_all_complete scope ranks125 linked (by decide +kernel) 125 22 (by decide)
    rows125 rows3376 actual125 actual3376 refl125 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check125))

private theorem pair126 : RangePair 126 127 :=
  onePair 126 (pair_covered ret_all_complete scope ranks126 linked (by decide +kernel) 126 22 (by decide)
    rows126 rows3375 actual126 actual3375 refl126 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check126))

theorem complete : RangePair 111 127 := 
  (joinPair (joinPair (joinPair (joinPair pair111 pair112) (joinPair pair113 pair114)) (joinPair (joinPair pair115 pair116) (joinPair pair117 pair118))) (joinPair (joinPair (joinPair pair119 pair120) (joinPair pair121 pair122)) (joinPair (joinPair pair123 pair124) (joinPair pair125 pair126))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0111_0127
