import Zimin.F42.BlockCatalogue.UpperBlocks.B1416_1441.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1416_1441
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk22912 {r : LabelGraph.Row} (h : r ∈ r022912) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk23040 {r : LabelGraph.Row} (h : r ∈ r023040) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk23168 {r : LabelGraph.Row} (h : r ∈ r023168) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk23296 {r : LabelGraph.Row} (h : r ∈ r023296) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk32384 {r : LabelGraph.Row} (h : r ∈ r032384) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk32512 {r : LabelGraph.Row} (h : r ∈ r032512) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk32640 {r : LabelGraph.Row} (h : r ∈ r032640) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk32768 {r : LabelGraph.Row} (h : r ∈ r032768) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1416 : rows1416 = (r022912.drop 93).take 11 := by decide +kernel
theorem actual1416 (r : LabelGraph.Row) (hr : r ∈ rows1416) : r ∈ blockRows := by
  rw [src1416] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1417 : rows1417 = (r022912.drop 104).take 10 := by decide +kernel
theorem actual1417 (r : LabelGraph.Row) (hr : r ∈ rows1417) : r ∈ blockRows := by
  rw [src1417] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1418 : rows1418 = (r022912.drop 114).take 10 := by decide +kernel
theorem actual1418 (r : LabelGraph.Row) (hr : r ∈ rows1418) : r ∈ blockRows := by
  rw [src1418] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1419 : rows1419 = (r022912.drop 124).take 4 ++ (r023040.drop 0).take 6 := by decide +kernel
theorem actual1419 (r : LabelGraph.Row) (hr : r ∈ rows1419) : r ∈ blockRows := by
  rw [src1419] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk22912 (mem_slice rfl h)) (fun h => chunk23040 (mem_slice rfl h))

private theorem src1420 : rows1420 = (r023040.drop 6).take 10 := by decide +kernel
theorem actual1420 (r : LabelGraph.Row) (hr : r ∈ rows1420) : r ∈ blockRows := by
  rw [src1420] at hr
  exact chunk23040 (mem_slice rfl hr)

private theorem src1421 : rows1421 = (r023040.drop 16).take 14 := by decide +kernel
theorem actual1421 (r : LabelGraph.Row) (hr : r ∈ rows1421) : r ∈ blockRows := by
  rw [src1421] at hr
  exact chunk23040 (mem_slice rfl hr)

private theorem src1422 : rows1422 = (r023040.drop 30).take 14 := by decide +kernel
theorem actual1422 (r : LabelGraph.Row) (hr : r ∈ rows1422) : r ∈ blockRows := by
  rw [src1422] at hr
  exact chunk23040 (mem_slice rfl hr)

private theorem src1423 : rows1423 = (r023040.drop 44).take 14 := by decide +kernel
theorem actual1423 (r : LabelGraph.Row) (hr : r ∈ rows1423) : r ∈ blockRows := by
  rw [src1423] at hr
  exact chunk23040 (mem_slice rfl hr)

private theorem src1424 : rows1424 = (r023040.drop 58).take 14 := by decide +kernel
theorem actual1424 (r : LabelGraph.Row) (hr : r ∈ rows1424) : r ∈ blockRows := by
  rw [src1424] at hr
  exact chunk23040 (mem_slice rfl hr)

private theorem src1425 : rows1425 = (r023040.drop 72).take 14 := by decide +kernel
theorem actual1425 (r : LabelGraph.Row) (hr : r ∈ rows1425) : r ∈ blockRows := by
  rw [src1425] at hr
  exact chunk23040 (mem_slice rfl hr)

private theorem src1426 : rows1426 = (r023040.drop 86).take 14 := by decide +kernel
theorem actual1426 (r : LabelGraph.Row) (hr : r ∈ rows1426) : r ∈ blockRows := by
  rw [src1426] at hr
  exact chunk23040 (mem_slice rfl hr)

private theorem src1427 : rows1427 = (r023040.drop 100).take 14 := by decide +kernel
theorem actual1427 (r : LabelGraph.Row) (hr : r ∈ rows1427) : r ∈ blockRows := by
  rw [src1427] at hr
  exact chunk23040 (mem_slice rfl hr)

private theorem src1428 : rows1428 = (r023040.drop 114).take 14 := by decide +kernel
theorem actual1428 (r : LabelGraph.Row) (hr : r ∈ rows1428) : r ∈ blockRows := by
  rw [src1428] at hr
  exact chunk23040 (mem_slice rfl hr)

private theorem src1429 : rows1429 = (r023168.drop 0).take 14 := by decide +kernel
theorem actual1429 (r : LabelGraph.Row) (hr : r ∈ rows1429) : r ∈ blockRows := by
  rw [src1429] at hr
  exact chunk23168 (mem_slice rfl hr)

private theorem src1430 : rows1430 = (r023168.drop 14).take 14 := by decide +kernel
theorem actual1430 (r : LabelGraph.Row) (hr : r ∈ rows1430) : r ∈ blockRows := by
  rw [src1430] at hr
  exact chunk23168 (mem_slice rfl hr)

private theorem src1431 : rows1431 = (r023168.drop 28).take 14 := by decide +kernel
theorem actual1431 (r : LabelGraph.Row) (hr : r ∈ rows1431) : r ∈ blockRows := by
  rw [src1431] at hr
  exact chunk23168 (mem_slice rfl hr)

private theorem src1432 : rows1432 = (r023168.drop 42).take 14 := by decide +kernel
theorem actual1432 (r : LabelGraph.Row) (hr : r ∈ rows1432) : r ∈ blockRows := by
  rw [src1432] at hr
  exact chunk23168 (mem_slice rfl hr)

private theorem src1433 : rows1433 = (r023168.drop 56).take 14 := by decide +kernel
theorem actual1433 (r : LabelGraph.Row) (hr : r ∈ rows1433) : r ∈ blockRows := by
  rw [src1433] at hr
  exact chunk23168 (mem_slice rfl hr)

private theorem src1434 : rows1434 = (r023168.drop 70).take 14 := by decide +kernel
theorem actual1434 (r : LabelGraph.Row) (hr : r ∈ rows1434) : r ∈ blockRows := by
  rw [src1434] at hr
  exact chunk23168 (mem_slice rfl hr)

private theorem src1435 : rows1435 = (r023168.drop 84).take 14 := by decide +kernel
theorem actual1435 (r : LabelGraph.Row) (hr : r ∈ rows1435) : r ∈ blockRows := by
  rw [src1435] at hr
  exact chunk23168 (mem_slice rfl hr)

private theorem src1436 : rows1436 = (r023168.drop 98).take 14 := by decide +kernel
theorem actual1436 (r : LabelGraph.Row) (hr : r ∈ rows1436) : r ∈ blockRows := by
  rw [src1436] at hr
  exact chunk23168 (mem_slice rfl hr)

private theorem src1437 : rows1437 = (r023168.drop 112).take 14 := by decide +kernel
theorem actual1437 (r : LabelGraph.Row) (hr : r ∈ rows1437) : r ∈ blockRows := by
  rw [src1437] at hr
  exact chunk23168 (mem_slice rfl hr)

private theorem src1438 : rows1438 = (r023168.drop 126).take 2 ++ (r023296.drop 0).take 16 := by decide +kernel
theorem actual1438 (r : LabelGraph.Row) (hr : r ∈ rows1438) : r ∈ blockRows := by
  rw [src1438] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk23168 (mem_slice rfl h)) (fun h => chunk23296 (mem_slice rfl h))

private theorem src1439 : rows1439 = (r023296.drop 16).take 14 := by decide +kernel
theorem actual1439 (r : LabelGraph.Row) (hr : r ∈ rows1439) : r ∈ blockRows := by
  rw [src1439] at hr
  exact chunk23296 (mem_slice rfl hr)

private theorem src1440 : rows1440 = (r023296.drop 30).take 14 := by decide +kernel
theorem actual1440 (r : LabelGraph.Row) (hr : r ∈ rows1440) : r ∈ blockRows := by
  rw [src1440] at hr
  exact chunk23296 (mem_slice rfl hr)

private theorem src2061 : rows2061 = (r032384.drop 90).take 14 := by decide +kernel
theorem actual2061 (r : LabelGraph.Row) (hr : r ∈ rows2061) : r ∈ blockRows := by
  rw [src2061] at hr
  exact chunk32384 (mem_slice rfl hr)

private theorem src2062 : rows2062 = (r032384.drop 104).take 14 := by decide +kernel
theorem actual2062 (r : LabelGraph.Row) (hr : r ∈ rows2062) : r ∈ blockRows := by
  rw [src2062] at hr
  exact chunk32384 (mem_slice rfl hr)

private theorem src2063 : rows2063 = (r032384.drop 118).take 10 ++ (r032512.drop 0).take 8 := by decide +kernel
theorem actual2063 (r : LabelGraph.Row) (hr : r ∈ rows2063) : r ∈ blockRows := by
  rw [src2063] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk32384 (mem_slice rfl h)) (fun h => chunk32512 (mem_slice rfl h))

private theorem src2064 : rows2064 = (r032512.drop 8).take 14 := by decide +kernel
theorem actual2064 (r : LabelGraph.Row) (hr : r ∈ rows2064) : r ∈ blockRows := by
  rw [src2064] at hr
  exact chunk32512 (mem_slice rfl hr)

private theorem src2065 : rows2065 = (r032512.drop 22).take 14 := by decide +kernel
theorem actual2065 (r : LabelGraph.Row) (hr : r ∈ rows2065) : r ∈ blockRows := by
  rw [src2065] at hr
  exact chunk32512 (mem_slice rfl hr)

private theorem src2066 : rows2066 = (r032512.drop 36).take 14 := by decide +kernel
theorem actual2066 (r : LabelGraph.Row) (hr : r ∈ rows2066) : r ∈ blockRows := by
  rw [src2066] at hr
  exact chunk32512 (mem_slice rfl hr)

private theorem src2067 : rows2067 = (r032512.drop 50).take 14 := by decide +kernel
theorem actual2067 (r : LabelGraph.Row) (hr : r ∈ rows2067) : r ∈ blockRows := by
  rw [src2067] at hr
  exact chunk32512 (mem_slice rfl hr)

private theorem src2068 : rows2068 = (r032512.drop 64).take 14 := by decide +kernel
theorem actual2068 (r : LabelGraph.Row) (hr : r ∈ rows2068) : r ∈ blockRows := by
  rw [src2068] at hr
  exact chunk32512 (mem_slice rfl hr)

private theorem src2069 : rows2069 = (r032512.drop 78).take 14 := by decide +kernel
theorem actual2069 (r : LabelGraph.Row) (hr : r ∈ rows2069) : r ∈ blockRows := by
  rw [src2069] at hr
  exact chunk32512 (mem_slice rfl hr)

private theorem src2070 : rows2070 = (r032512.drop 92).take 14 := by decide +kernel
theorem actual2070 (r : LabelGraph.Row) (hr : r ∈ rows2070) : r ∈ blockRows := by
  rw [src2070] at hr
  exact chunk32512 (mem_slice rfl hr)

private theorem src2071 : rows2071 = (r032512.drop 106).take 14 := by decide +kernel
theorem actual2071 (r : LabelGraph.Row) (hr : r ∈ rows2071) : r ∈ blockRows := by
  rw [src2071] at hr
  exact chunk32512 (mem_slice rfl hr)

private theorem src2072 : rows2072 = (r032512.drop 120).take 8 ++ (r032640.drop 0).take 6 := by decide +kernel
theorem actual2072 (r : LabelGraph.Row) (hr : r ∈ rows2072) : r ∈ blockRows := by
  rw [src2072] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk32512 (mem_slice rfl h)) (fun h => chunk32640 (mem_slice rfl h))

private theorem src2073 : rows2073 = (r032640.drop 6).take 14 := by decide +kernel
theorem actual2073 (r : LabelGraph.Row) (hr : r ∈ rows2073) : r ∈ blockRows := by
  rw [src2073] at hr
  exact chunk32640 (mem_slice rfl hr)

private theorem src2074 : rows2074 = (r032640.drop 20).take 14 := by decide +kernel
theorem actual2074 (r : LabelGraph.Row) (hr : r ∈ rows2074) : r ∈ blockRows := by
  rw [src2074] at hr
  exact chunk32640 (mem_slice rfl hr)

private theorem src2075 : rows2075 = (r032640.drop 34).take 14 := by decide +kernel
theorem actual2075 (r : LabelGraph.Row) (hr : r ∈ rows2075) : r ∈ blockRows := by
  rw [src2075] at hr
  exact chunk32640 (mem_slice rfl hr)

private theorem src2076 : rows2076 = (r032640.drop 48).take 14 := by decide +kernel
theorem actual2076 (r : LabelGraph.Row) (hr : r ∈ rows2076) : r ∈ blockRows := by
  rw [src2076] at hr
  exact chunk32640 (mem_slice rfl hr)

private theorem src2077 : rows2077 = (r032640.drop 62).take 14 := by decide +kernel
theorem actual2077 (r : LabelGraph.Row) (hr : r ∈ rows2077) : r ∈ blockRows := by
  rw [src2077] at hr
  exact chunk32640 (mem_slice rfl hr)

private theorem src2078 : rows2078 = (r032640.drop 76).take 14 := by decide +kernel
theorem actual2078 (r : LabelGraph.Row) (hr : r ∈ rows2078) : r ∈ blockRows := by
  rw [src2078] at hr
  exact chunk32640 (mem_slice rfl hr)

private theorem src2079 : rows2079 = (r032640.drop 90).take 14 := by decide +kernel
theorem actual2079 (r : LabelGraph.Row) (hr : r ∈ rows2079) : r ∈ blockRows := by
  rw [src2079] at hr
  exact chunk32640 (mem_slice rfl hr)

private theorem src2080 : rows2080 = (r032640.drop 104).take 14 := by decide +kernel
theorem actual2080 (r : LabelGraph.Row) (hr : r ∈ rows2080) : r ∈ blockRows := by
  rw [src2080] at hr
  exact chunk32640 (mem_slice rfl hr)

private theorem src2081 : rows2081 = (r032640.drop 118).take 10 := by decide +kernel
theorem actual2081 (r : LabelGraph.Row) (hr : r ∈ rows2081) : r ∈ blockRows := by
  rw [src2081] at hr
  exact chunk32640 (mem_slice rfl hr)

private theorem src2082 : rows2082 = (r032768.drop 0).take 10 := by decide +kernel
theorem actual2082 (r : LabelGraph.Row) (hr : r ∈ rows2082) : r ∈ blockRows := by
  rw [src2082] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2083 : rows2083 = (r032768.drop 10).take 10 := by decide +kernel
theorem actual2083 (r : LabelGraph.Row) (hr : r ∈ rows2083) : r ∈ blockRows := by
  rw [src2083] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2084 : rows2084 = (r032768.drop 20).take 10 := by decide +kernel
theorem actual2084 (r : LabelGraph.Row) (hr : r ∈ rows2084) : r ∈ blockRows := by
  rw [src2084] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2085 : rows2085 = (r032768.drop 30).take 11 := by decide +kernel
theorem actual2085 (r : LabelGraph.Row) (hr : r ∈ rows2085) : r ∈ blockRows := by
  rw [src2085] at hr
  exact chunk32768 (mem_slice rfl hr)

theorem refl1416 : ∀ r ∈ rows1416, ∃ q ∈ rows2085, MirrorRow r q :=
  reflectRow_reached rows1416 rows2085 (by decide +kernel)

theorem refl1417 : ∀ r ∈ rows1417, ∃ q ∈ rows2084, MirrorRow r q :=
  reflectRow_reached rows1417 rows2084 (by decide +kernel)

theorem refl1418 : ∀ r ∈ rows1418, ∃ q ∈ rows2083, MirrorRow r q :=
  reflectRow_reached rows1418 rows2083 (by decide +kernel)

theorem refl1419 : ∀ r ∈ rows1419, ∃ q ∈ rows2082, MirrorRow r q :=
  reflectRow_reached rows1419 rows2082 (by decide +kernel)

theorem refl1420 : ∀ r ∈ rows1420, ∃ q ∈ rows2081, MirrorRow r q :=
  reflectRow_reached rows1420 rows2081 (by decide +kernel)

theorem refl1421 : ∀ r ∈ rows1421, ∃ q ∈ rows2080, MirrorRow r q :=
  reflectRow_reached rows1421 rows2080 (by decide +kernel)

theorem refl1422 : ∀ r ∈ rows1422, ∃ q ∈ rows2079, MirrorRow r q :=
  reflectRow_reached rows1422 rows2079 (by decide +kernel)

theorem refl1423 : ∀ r ∈ rows1423, ∃ q ∈ rows2078, MirrorRow r q :=
  reflectRow_reached rows1423 rows2078 (by decide +kernel)

theorem refl1424 : ∀ r ∈ rows1424, ∃ q ∈ rows2077, MirrorRow r q :=
  reflectRow_reached rows1424 rows2077 (by decide +kernel)

theorem refl1425 : ∀ r ∈ rows1425, ∃ q ∈ rows2076, MirrorRow r q :=
  reflectRow_reached rows1425 rows2076 (by decide +kernel)

theorem refl1426 : ∀ r ∈ rows1426, ∃ q ∈ rows2075, MirrorRow r q :=
  reflectRow_reached rows1426 rows2075 (by decide +kernel)

theorem refl1427 : ∀ r ∈ rows1427, ∃ q ∈ rows2074, MirrorRow r q :=
  reflectRow_reached rows1427 rows2074 (by decide +kernel)

theorem refl1428 : ∀ r ∈ rows1428, ∃ q ∈ rows2073, MirrorRow r q :=
  reflectRow_reached rows1428 rows2073 (by decide +kernel)

theorem refl1429 : ∀ r ∈ rows1429, ∃ q ∈ rows2072, MirrorRow r q :=
  reflectRow_reached rows1429 rows2072 (by decide +kernel)

theorem refl1430 : ∀ r ∈ rows1430, ∃ q ∈ rows2071, MirrorRow r q :=
  reflectRow_reached rows1430 rows2071 (by decide +kernel)

theorem refl1431 : ∀ r ∈ rows1431, ∃ q ∈ rows2070, MirrorRow r q :=
  reflectRow_reached rows1431 rows2070 (by decide +kernel)

theorem refl1432 : ∀ r ∈ rows1432, ∃ q ∈ rows2069, MirrorRow r q :=
  reflectRow_reached rows1432 rows2069 (by decide +kernel)

theorem refl1433 : ∀ r ∈ rows1433, ∃ q ∈ rows2068, MirrorRow r q :=
  reflectRow_reached rows1433 rows2068 (by decide +kernel)

theorem refl1434 : ∀ r ∈ rows1434, ∃ q ∈ rows2067, MirrorRow r q :=
  reflectRow_reached rows1434 rows2067 (by decide +kernel)

theorem refl1435 : ∀ r ∈ rows1435, ∃ q ∈ rows2066, MirrorRow r q :=
  reflectRow_reached rows1435 rows2066 (by decide +kernel)

theorem refl1436 : ∀ r ∈ rows1436, ∃ q ∈ rows2065, MirrorRow r q :=
  reflectRow_reached rows1436 rows2065 (by decide +kernel)

theorem refl1437 : ∀ r ∈ rows1437, ∃ q ∈ rows2064, MirrorRow r q :=
  reflectRow_reached rows1437 rows2064 (by decide +kernel)

theorem refl1438 : ∀ r ∈ rows1438, ∃ q ∈ rows2063, MirrorRow r q :=
  reflectRow_reached rows1438 rows2063 (by decide +kernel)

theorem refl1439 : ∀ r ∈ rows1439, ∃ q ∈ rows2062, MirrorRow r q :=
  reflectRow_reached rows1439 rows2062 (by decide +kernel)

theorem refl1440 : ∀ r ∈ rows1440, ∃ q ∈ rows2061, MirrorRow r q :=
  reflectRow_reached rows1440 rows2061 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1416 : RangePair 1416 1417 :=
  onePair 1416 (pair_covered ret_all_complete scope ranks1416 linked (by decide +kernel) 1416 22 (by decide)
    rows1416 rows2085 actual1416 actual2085 refl1416 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1416))

private theorem pair1417 : RangePair 1417 1418 :=
  onePair 1417 (pair_covered ret_all_complete scope ranks1417 linked (by decide +kernel) 1417 22 (by decide)
    rows1417 rows2084 actual1417 actual2084 refl1417 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1417))

private theorem pair1418 : RangePair 1418 1419 :=
  onePair 1418 (pair_covered ret_all_complete scope ranks1418 linked (by decide +kernel) 1418 22 (by decide)
    rows1418 rows2083 actual1418 actual2083 refl1418 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1418))

private theorem pair1419 : RangePair 1419 1420 :=
  onePair 1419 (pair_covered ret_all_complete scope ranks1419 linked (by decide +kernel) 1419 22 (by decide)
    rows1419 rows2082 actual1419 actual2082 refl1419 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1419))

private theorem pair1420 : RangePair 1420 1421 :=
  onePair 1420 (pair_covered ret_all_complete scope ranks1420 linked (by decide +kernel) 1420 22 (by decide)
    rows1420 rows2081 actual1420 actual2081 refl1420 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1420))

private theorem pair1421 : RangePair 1421 1422 :=
  onePair 1421 (pair_covered ret_all_complete scope ranks1421 linked (by decide +kernel) 1421 22 (by decide)
    rows1421 rows2080 actual1421 actual2080 refl1421 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1421))

private theorem pair1422 : RangePair 1422 1423 :=
  onePair 1422 (pair_covered ret_all_complete scope ranks1422 linked (by decide +kernel) 1422 22 (by decide)
    rows1422 rows2079 actual1422 actual2079 refl1422 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1422))

private theorem pair1423 : RangePair 1423 1424 :=
  onePair 1423 (pair_covered ret_all_complete scope ranks1423 linked (by decide +kernel) 1423 22 (by decide)
    rows1423 rows2078 actual1423 actual2078 refl1423 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1423))

private theorem pair1424 : RangePair 1424 1425 :=
  onePair 1424 (pair_covered ret_all_complete scope ranks1424 linked (by decide +kernel) 1424 22 (by decide)
    rows1424 rows2077 actual1424 actual2077 refl1424 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1424))

private theorem pair1425 : RangePair 1425 1426 :=
  onePair 1425 (pair_covered ret_all_complete scope ranks1425 linked (by decide +kernel) 1425 22 (by decide)
    rows1425 rows2076 actual1425 actual2076 refl1425 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1425))

private theorem pair1426 : RangePair 1426 1427 :=
  onePair 1426 (pair_covered ret_all_complete scope ranks1426 linked (by decide +kernel) 1426 22 (by decide)
    rows1426 rows2075 actual1426 actual2075 refl1426 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1426))

private theorem pair1427 : RangePair 1427 1428 :=
  onePair 1427 (pair_covered ret_all_complete scope ranks1427 linked (by decide +kernel) 1427 22 (by decide)
    rows1427 rows2074 actual1427 actual2074 refl1427 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1427))

private theorem pair1428 : RangePair 1428 1429 :=
  onePair 1428 (pair_covered ret_all_complete scope ranks1428 linked (by decide +kernel) 1428 22 (by decide)
    rows1428 rows2073 actual1428 actual2073 refl1428 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1428))

private theorem pair1429 : RangePair 1429 1430 :=
  onePair 1429 (pair_covered ret_all_complete scope ranks1429 linked (by decide +kernel) 1429 22 (by decide)
    rows1429 rows2072 actual1429 actual2072 refl1429 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1429))

private theorem pair1430 : RangePair 1430 1431 :=
  onePair 1430 (pair_covered ret_all_complete scope ranks1430 linked (by decide +kernel) 1430 22 (by decide)
    rows1430 rows2071 actual1430 actual2071 refl1430 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1430))

private theorem pair1431 : RangePair 1431 1432 :=
  onePair 1431 (pair_covered ret_all_complete scope ranks1431 linked (by decide +kernel) 1431 22 (by decide)
    rows1431 rows2070 actual1431 actual2070 refl1431 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1431))

private theorem pair1432 : RangePair 1432 1433 :=
  onePair 1432 (pair_covered ret_all_complete scope ranks1432 linked (by decide +kernel) 1432 22 (by decide)
    rows1432 rows2069 actual1432 actual2069 refl1432 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1432))

private theorem pair1433 : RangePair 1433 1434 :=
  onePair 1433 (pair_covered ret_all_complete scope ranks1433 linked (by decide +kernel) 1433 22 (by decide)
    rows1433 rows2068 actual1433 actual2068 refl1433 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1433))

private theorem pair1434 : RangePair 1434 1435 :=
  onePair 1434 (pair_covered ret_all_complete scope ranks1434 linked (by decide +kernel) 1434 22 (by decide)
    rows1434 rows2067 actual1434 actual2067 refl1434 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1434))

private theorem pair1435 : RangePair 1435 1436 :=
  onePair 1435 (pair_covered ret_all_complete scope ranks1435 linked (by decide +kernel) 1435 22 (by decide)
    rows1435 rows2066 actual1435 actual2066 refl1435 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1435))

private theorem pair1436 : RangePair 1436 1437 :=
  onePair 1436 (pair_covered ret_all_complete scope ranks1436 linked (by decide +kernel) 1436 22 (by decide)
    rows1436 rows2065 actual1436 actual2065 refl1436 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1436))

private theorem pair1437 : RangePair 1437 1438 :=
  onePair 1437 (pair_covered ret_all_complete scope ranks1437 linked (by decide +kernel) 1437 22 (by decide)
    rows1437 rows2064 actual1437 actual2064 refl1437 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1437))

private theorem pair1438 : RangePair 1438 1439 :=
  onePair 1438 (pair_covered ret_all_complete scope ranks1438 linked (by decide +kernel) 1438 22 (by decide)
    rows1438 rows2063 actual1438 actual2063 refl1438 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1438))

private theorem pair1439 : RangePair 1439 1440 :=
  onePair 1439 (pair_covered ret_all_complete scope ranks1439 linked (by decide +kernel) 1439 22 (by decide)
    rows1439 rows2062 actual1439 actual2062 refl1439 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1439))

private theorem pair1440 : RangePair 1440 1441 :=
  onePair 1440 (pair_covered ret_all_complete scope ranks1440 linked (by decide +kernel) 1440 22 (by decide)
    rows1440 rows2061 actual1440 actual2061 refl1440 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1440))

theorem complete : RangePair 1416 1441 := 
  (joinPair (joinPair (joinPair (joinPair pair1416 (joinPair pair1417 pair1418)) (joinPair pair1419 (joinPair pair1420 pair1421))) (joinPair (joinPair pair1422 (joinPair pair1423 pair1424)) (joinPair pair1425 (joinPair pair1426 pair1427)))) (joinPair (joinPair (joinPair pair1428 (joinPair pair1429 pair1430)) (joinPair pair1431 (joinPair pair1432 pair1433))) (joinPair (joinPair pair1434 (joinPair pair1435 pair1436)) (joinPair (joinPair pair1437 pair1438) (joinPair pair1439 pair1440)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1416_1441
