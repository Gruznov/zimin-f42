import Zimin.F42.BlockCatalogue.UpperBlocks.B1333_1349.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1333_1349
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk21888 {r : LabelGraph.Row} (h : r ∈ r021888) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk22016 {r : LabelGraph.Row} (h : r ∈ r022016) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk22144 {r : LabelGraph.Row} (h : r ∈ r022144) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk33536 {r : LabelGraph.Row} (h : r ∈ r033536) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk33664 {r : LabelGraph.Row} (h : r ∈ r033664) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk33792 {r : LabelGraph.Row} (h : r ∈ r033792) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk33920 {r : LabelGraph.Row} (h : r ∈ r033920) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1333 : rows1333 = (r021888.drop 3).take 15 := by decide +kernel
theorem actual1333 (r : LabelGraph.Row) (hr : r ∈ rows1333) : r ∈ blockRows := by
  rw [src1333] at hr
  exact chunk21888 (mem_slice rfl hr)

private theorem src1334 : rows1334 = (r021888.drop 18).take 12 := by decide +kernel
theorem actual1334 (r : LabelGraph.Row) (hr : r ∈ rows1334) : r ∈ blockRows := by
  rw [src1334] at hr
  exact chunk21888 (mem_slice rfl hr)

private theorem src1335 : rows1335 = (r021888.drop 30).take 18 := by decide +kernel
theorem actual1335 (r : LabelGraph.Row) (hr : r ∈ rows1335) : r ∈ blockRows := by
  rw [src1335] at hr
  exact chunk21888 (mem_slice rfl hr)

private theorem src1336 : rows1336 = (r021888.drop 48).take 15 := by decide +kernel
theorem actual1336 (r : LabelGraph.Row) (hr : r ∈ rows1336) : r ∈ blockRows := by
  rw [src1336] at hr
  exact chunk21888 (mem_slice rfl hr)

private theorem src1337 : rows1337 = (r021888.drop 63).take 11 := by decide +kernel
theorem actual1337 (r : LabelGraph.Row) (hr : r ∈ rows1337) : r ∈ blockRows := by
  rw [src1337] at hr
  exact chunk21888 (mem_slice rfl hr)

private theorem src1338 : rows1338 = (r021888.drop 74).take 15 := by decide +kernel
theorem actual1338 (r : LabelGraph.Row) (hr : r ∈ rows1338) : r ∈ blockRows := by
  rw [src1338] at hr
  exact chunk21888 (mem_slice rfl hr)

private theorem src1339 : rows1339 = (r021888.drop 89).take 13 := by decide +kernel
theorem actual1339 (r : LabelGraph.Row) (hr : r ∈ rows1339) : r ∈ blockRows := by
  rw [src1339] at hr
  exact chunk21888 (mem_slice rfl hr)

private theorem src1340 : rows1340 = (r021888.drop 102).take 21 := by decide +kernel
theorem actual1340 (r : LabelGraph.Row) (hr : r ∈ rows1340) : r ∈ blockRows := by
  rw [src1340] at hr
  exact chunk21888 (mem_slice rfl hr)

private theorem src1341 : rows1341 = (r021888.drop 123).take 5 ++ (r022016.drop 0).take 16 := by decide +kernel
theorem actual1341 (r : LabelGraph.Row) (hr : r ∈ rows1341) : r ∈ blockRows := by
  rw [src1341] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk21888 (mem_slice rfl h)) (fun h => chunk22016 (mem_slice rfl h))

private theorem src1342 : rows1342 = (r022016.drop 16).take 21 := by decide +kernel
theorem actual1342 (r : LabelGraph.Row) (hr : r ∈ rows1342) : r ∈ blockRows := by
  rw [src1342] at hr
  exact chunk22016 (mem_slice rfl hr)

private theorem src1343 : rows1343 = (r022016.drop 37).take 21 := by decide +kernel
theorem actual1343 (r : LabelGraph.Row) (hr : r ∈ rows1343) : r ∈ blockRows := by
  rw [src1343] at hr
  exact chunk22016 (mem_slice rfl hr)

private theorem src1344 : rows1344 = (r022016.drop 58).take 13 := by decide +kernel
theorem actual1344 (r : LabelGraph.Row) (hr : r ∈ rows1344) : r ∈ blockRows := by
  rw [src1344] at hr
  exact chunk22016 (mem_slice rfl hr)

private theorem src1345 : rows1345 = (r022016.drop 71).take 21 := by decide +kernel
theorem actual1345 (r : LabelGraph.Row) (hr : r ∈ rows1345) : r ∈ blockRows := by
  rw [src1345] at hr
  exact chunk22016 (mem_slice rfl hr)

private theorem src1346 : rows1346 = (r022016.drop 92).take 21 := by decide +kernel
theorem actual1346 (r : LabelGraph.Row) (hr : r ∈ rows1346) : r ∈ blockRows := by
  rw [src1346] at hr
  exact chunk22016 (mem_slice rfl hr)

private theorem src1347 : rows1347 = (r022016.drop 113).take 15 ++ (r022144.drop 0).take 6 := by decide +kernel
theorem actual1347 (r : LabelGraph.Row) (hr : r ∈ rows1347) : r ∈ blockRows := by
  rw [src1347] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk22016 (mem_slice rfl h)) (fun h => chunk22144 (mem_slice rfl h))

private theorem src1348 : rows1348 = (r022144.drop 6).take 21 := by decide +kernel
theorem actual1348 (r : LabelGraph.Row) (hr : r ∈ rows1348) : r ∈ blockRows := by
  rw [src1348] at hr
  exact chunk22144 (mem_slice rfl hr)

private theorem src2153 : rows2153 = (r033536.drop 107).take 21 := by decide +kernel
theorem actual2153 (r : LabelGraph.Row) (hr : r ∈ rows2153) : r ∈ blockRows := by
  rw [src2153] at hr
  exact chunk33536 (mem_slice rfl hr)

private theorem src2154 : rows2154 = (r033664.drop 0).take 21 := by decide +kernel
theorem actual2154 (r : LabelGraph.Row) (hr : r ∈ rows2154) : r ∈ blockRows := by
  rw [src2154] at hr
  exact chunk33664 (mem_slice rfl hr)

private theorem src2155 : rows2155 = (r033664.drop 21).take 21 := by decide +kernel
theorem actual2155 (r : LabelGraph.Row) (hr : r ∈ rows2155) : r ∈ blockRows := by
  rw [src2155] at hr
  exact chunk33664 (mem_slice rfl hr)

private theorem src2156 : rows2156 = (r033664.drop 42).take 21 := by decide +kernel
theorem actual2156 (r : LabelGraph.Row) (hr : r ∈ rows2156) : r ∈ blockRows := by
  rw [src2156] at hr
  exact chunk33664 (mem_slice rfl hr)

private theorem src2157 : rows2157 = (r033664.drop 63).take 13 := by decide +kernel
theorem actual2157 (r : LabelGraph.Row) (hr : r ∈ rows2157) : r ∈ blockRows := by
  rw [src2157] at hr
  exact chunk33664 (mem_slice rfl hr)

private theorem src2158 : rows2158 = (r033664.drop 76).take 21 := by decide +kernel
theorem actual2158 (r : LabelGraph.Row) (hr : r ∈ rows2158) : r ∈ blockRows := by
  rw [src2158] at hr
  exact chunk33664 (mem_slice rfl hr)

private theorem src2159 : rows2159 = (r033664.drop 97).take 21 := by decide +kernel
theorem actual2159 (r : LabelGraph.Row) (hr : r ∈ rows2159) : r ∈ blockRows := by
  rw [src2159] at hr
  exact chunk33664 (mem_slice rfl hr)

private theorem src2160 : rows2160 = (r033664.drop 118).take 10 ++ (r033792.drop 0).take 11 := by decide +kernel
theorem actual2160 (r : LabelGraph.Row) (hr : r ∈ rows2160) : r ∈ blockRows := by
  rw [src2160] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk33664 (mem_slice rfl h)) (fun h => chunk33792 (mem_slice rfl h))

private theorem src2161 : rows2161 = (r033792.drop 11).take 21 := by decide +kernel
theorem actual2161 (r : LabelGraph.Row) (hr : r ∈ rows2161) : r ∈ blockRows := by
  rw [src2161] at hr
  exact chunk33792 (mem_slice rfl hr)

private theorem src2162 : rows2162 = (r033792.drop 32).take 13 := by decide +kernel
theorem actual2162 (r : LabelGraph.Row) (hr : r ∈ rows2162) : r ∈ blockRows := by
  rw [src2162] at hr
  exact chunk33792 (mem_slice rfl hr)

private theorem src2163 : rows2163 = (r033792.drop 45).take 15 := by decide +kernel
theorem actual2163 (r : LabelGraph.Row) (hr : r ∈ rows2163) : r ∈ blockRows := by
  rw [src2163] at hr
  exact chunk33792 (mem_slice rfl hr)

private theorem src2164 : rows2164 = (r033792.drop 60).take 11 := by decide +kernel
theorem actual2164 (r : LabelGraph.Row) (hr : r ∈ rows2164) : r ∈ blockRows := by
  rw [src2164] at hr
  exact chunk33792 (mem_slice rfl hr)

private theorem src2165 : rows2165 = (r033792.drop 71).take 15 := by decide +kernel
theorem actual2165 (r : LabelGraph.Row) (hr : r ∈ rows2165) : r ∈ blockRows := by
  rw [src2165] at hr
  exact chunk33792 (mem_slice rfl hr)

private theorem src2166 : rows2166 = (r033792.drop 86).take 18 := by decide +kernel
theorem actual2166 (r : LabelGraph.Row) (hr : r ∈ rows2166) : r ∈ blockRows := by
  rw [src2166] at hr
  exact chunk33792 (mem_slice rfl hr)

private theorem src2167 : rows2167 = (r033792.drop 104).take 12 := by decide +kernel
theorem actual2167 (r : LabelGraph.Row) (hr : r ∈ rows2167) : r ∈ blockRows := by
  rw [src2167] at hr
  exact chunk33792 (mem_slice rfl hr)

private theorem src2168 : rows2168 = (r033792.drop 116).take 12 ++ (r033920.drop 0).take 3 := by decide +kernel
theorem actual2168 (r : LabelGraph.Row) (hr : r ∈ rows2168) : r ∈ blockRows := by
  rw [src2168] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk33792 (mem_slice rfl h)) (fun h => chunk33920 (mem_slice rfl h))

theorem refl1333 : ∀ r ∈ rows1333, ∃ q ∈ rows2168, MirrorRow r q :=
  reflectRow_reached rows1333 rows2168 (by decide +kernel)

theorem refl1334 : ∀ r ∈ rows1334, ∃ q ∈ rows2167, MirrorRow r q :=
  reflectRow_reached rows1334 rows2167 (by decide +kernel)

theorem refl1335 : ∀ r ∈ rows1335, ∃ q ∈ rows2166, MirrorRow r q :=
  reflectRow_reached rows1335 rows2166 (by decide +kernel)

theorem refl1336 : ∀ r ∈ rows1336, ∃ q ∈ rows2165, MirrorRow r q :=
  reflectRow_reached rows1336 rows2165 (by decide +kernel)

theorem refl1337 : ∀ r ∈ rows1337, ∃ q ∈ rows2164, MirrorRow r q :=
  reflectRow_reached rows1337 rows2164 (by decide +kernel)

theorem refl1338 : ∀ r ∈ rows1338, ∃ q ∈ rows2163, MirrorRow r q :=
  reflectRow_reached rows1338 rows2163 (by decide +kernel)

theorem refl1339 : ∀ r ∈ rows1339, ∃ q ∈ rows2162, MirrorRow r q :=
  reflectRow_reached rows1339 rows2162 (by decide +kernel)

theorem refl1340 : ∀ r ∈ rows1340, ∃ q ∈ rows2161, MirrorRow r q :=
  reflectRow_reached rows1340 rows2161 (by decide +kernel)

theorem refl1341 : ∀ r ∈ rows1341, ∃ q ∈ rows2160, MirrorRow r q :=
  reflectRow_reached rows1341 rows2160 (by decide +kernel)

theorem refl1342 : ∀ r ∈ rows1342, ∃ q ∈ rows2159, MirrorRow r q :=
  reflectRow_reached rows1342 rows2159 (by decide +kernel)

theorem refl1343 : ∀ r ∈ rows1343, ∃ q ∈ rows2158, MirrorRow r q :=
  reflectRow_reached rows1343 rows2158 (by decide +kernel)

theorem refl1344 : ∀ r ∈ rows1344, ∃ q ∈ rows2157, MirrorRow r q :=
  reflectRow_reached rows1344 rows2157 (by decide +kernel)

theorem refl1345 : ∀ r ∈ rows1345, ∃ q ∈ rows2156, MirrorRow r q :=
  reflectRow_reached rows1345 rows2156 (by decide +kernel)

theorem refl1346 : ∀ r ∈ rows1346, ∃ q ∈ rows2155, MirrorRow r q :=
  reflectRow_reached rows1346 rows2155 (by decide +kernel)

theorem refl1347 : ∀ r ∈ rows1347, ∃ q ∈ rows2154, MirrorRow r q :=
  reflectRow_reached rows1347 rows2154 (by decide +kernel)

theorem refl1348 : ∀ r ∈ rows1348, ∃ q ∈ rows2153, MirrorRow r q :=
  reflectRow_reached rows1348 rows2153 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1333 : RangePair 1333 1334 :=
  onePair 1333 (pair_covered ret_all_complete scope ranks1333 linked (by decide +kernel) 1333 22 (by decide)
    rows1333 rows2168 actual1333 actual2168 refl1333 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1333))

private theorem pair1334 : RangePair 1334 1335 :=
  onePair 1334 (pair_covered ret_all_complete scope ranks1334 linked (by decide +kernel) 1334 22 (by decide)
    rows1334 rows2167 actual1334 actual2167 refl1334 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1334))

private theorem pair1335 : RangePair 1335 1336 :=
  onePair 1335 (pair_covered ret_all_complete scope ranks1335 linked (by decide +kernel) 1335 22 (by decide)
    rows1335 rows2166 actual1335 actual2166 refl1335 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1335))

private theorem pair1336 : RangePair 1336 1337 :=
  onePair 1336 (pair_covered ret_all_complete scope ranks1336 linked (by decide +kernel) 1336 22 (by decide)
    rows1336 rows2165 actual1336 actual2165 refl1336 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1336))

private theorem pair1337 : RangePair 1337 1338 :=
  onePair 1337 (pair_covered ret_all_complete scope ranks1337 linked (by decide +kernel) 1337 22 (by decide)
    rows1337 rows2164 actual1337 actual2164 refl1337 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1337))

private theorem pair1338 : RangePair 1338 1339 :=
  onePair 1338 (pair_covered ret_all_complete scope ranks1338 linked (by decide +kernel) 1338 22 (by decide)
    rows1338 rows2163 actual1338 actual2163 refl1338 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1338))

private theorem pair1339 : RangePair 1339 1340 :=
  onePair 1339 (pair_covered ret_all_complete scope ranks1339 linked (by decide +kernel) 1339 22 (by decide)
    rows1339 rows2162 actual1339 actual2162 refl1339 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1339))

private theorem pair1340 : RangePair 1340 1341 :=
  onePair 1340 (pair_covered ret_all_complete scope ranks1340 linked (by decide +kernel) 1340 22 (by decide)
    rows1340 rows2161 actual1340 actual2161 refl1340 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1340))

private theorem pair1341 : RangePair 1341 1342 :=
  onePair 1341 (pair_covered ret_all_complete scope ranks1341 linked (by decide +kernel) 1341 22 (by decide)
    rows1341 rows2160 actual1341 actual2160 refl1341 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1341))

private theorem pair1342 : RangePair 1342 1343 :=
  onePair 1342 (pair_covered ret_all_complete scope ranks1342 linked (by decide +kernel) 1342 22 (by decide)
    rows1342 rows2159 actual1342 actual2159 refl1342 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1342))

private theorem pair1343 : RangePair 1343 1344 :=
  onePair 1343 (pair_covered ret_all_complete scope ranks1343 linked (by decide +kernel) 1343 22 (by decide)
    rows1343 rows2158 actual1343 actual2158 refl1343 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1343))

private theorem pair1344 : RangePair 1344 1345 :=
  onePair 1344 (pair_covered ret_all_complete scope ranks1344 linked (by decide +kernel) 1344 22 (by decide)
    rows1344 rows2157 actual1344 actual2157 refl1344 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1344))

private theorem pair1345 : RangePair 1345 1346 :=
  onePair 1345 (pair_covered ret_all_complete scope ranks1345 linked (by decide +kernel) 1345 22 (by decide)
    rows1345 rows2156 actual1345 actual2156 refl1345 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1345))

private theorem pair1346 : RangePair 1346 1347 :=
  onePair 1346 (pair_covered ret_all_complete scope ranks1346 linked (by decide +kernel) 1346 22 (by decide)
    rows1346 rows2155 actual1346 actual2155 refl1346 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1346))

private theorem pair1347 : RangePair 1347 1348 :=
  onePair 1347 (pair_covered ret_all_complete scope ranks1347 linked (by decide +kernel) 1347 22 (by decide)
    rows1347 rows2154 actual1347 actual2154 refl1347 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1347))

private theorem pair1348 : RangePair 1348 1349 :=
  onePair 1348 (pair_covered ret_all_complete scope ranks1348 linked (by decide +kernel) 1348 22 (by decide)
    rows1348 rows2153 actual1348 actual2153 refl1348 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1348))

theorem complete : RangePair 1333 1349 := 
  (joinPair (joinPair (joinPair (joinPair pair1333 pair1334) (joinPair pair1335 pair1336)) (joinPair (joinPair pair1337 pair1338) (joinPair pair1339 pair1340))) (joinPair (joinPair (joinPair pair1341 pair1342) (joinPair pair1343 pair1344)) (joinPair (joinPair pair1345 pair1346) (joinPair pair1347 pair1348))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1333_1349
