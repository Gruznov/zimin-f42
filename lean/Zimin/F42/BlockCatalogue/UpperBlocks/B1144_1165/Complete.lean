import Zimin.F42.BlockCatalogue.UpperBlocks.B1144_1165.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1144_1165
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk19200 {r : LabelGraph.Row} (h : r ∈ r019200) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk19328 {r : LabelGraph.Row} (h : r ∈ r019328) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk19456 {r : LabelGraph.Row} (h : r ∈ r019456) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk36224 {r : LabelGraph.Row} (h : r ∈ r036224) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk36352 {r : LabelGraph.Row} (h : r ∈ r036352) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk36480 {r : LabelGraph.Row} (h : r ∈ r036480) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1144 : rows1144 = (r019200.drop 6).take 15 := by decide +kernel
theorem actual1144 (r : LabelGraph.Row) (hr : r ∈ rows1144) : r ∈ blockRows := by
  rw [src1144] at hr
  exact chunk19200 (mem_slice rfl hr)

private theorem src1145 : rows1145 = (r019200.drop 21).take 12 := by decide +kernel
theorem actual1145 (r : LabelGraph.Row) (hr : r ∈ rows1145) : r ∈ blockRows := by
  rw [src1145] at hr
  exact chunk19200 (mem_slice rfl hr)

private theorem src1146 : rows1146 = (r019200.drop 33).take 18 := by decide +kernel
theorem actual1146 (r : LabelGraph.Row) (hr : r ∈ rows1146) : r ∈ blockRows := by
  rw [src1146] at hr
  exact chunk19200 (mem_slice rfl hr)

private theorem src1147 : rows1147 = (r019200.drop 51).take 15 := by decide +kernel
theorem actual1147 (r : LabelGraph.Row) (hr : r ∈ rows1147) : r ∈ blockRows := by
  rw [src1147] at hr
  exact chunk19200 (mem_slice rfl hr)

private theorem src1148 : rows1148 = (r019200.drop 66).take 11 := by decide +kernel
theorem actual1148 (r : LabelGraph.Row) (hr : r ∈ rows1148) : r ∈ blockRows := by
  rw [src1148] at hr
  exact chunk19200 (mem_slice rfl hr)

private theorem src1149 : rows1149 = (r019200.drop 77).take 15 := by decide +kernel
theorem actual1149 (r : LabelGraph.Row) (hr : r ∈ rows1149) : r ∈ blockRows := by
  rw [src1149] at hr
  exact chunk19200 (mem_slice rfl hr)

private theorem src1150 : rows1150 = (r019200.drop 92).take 12 := by decide +kernel
theorem actual1150 (r : LabelGraph.Row) (hr : r ∈ rows1150) : r ∈ blockRows := by
  rw [src1150] at hr
  exact chunk19200 (mem_slice rfl hr)

private theorem src1151 : rows1151 = (r019200.drop 104).take 15 := by decide +kernel
theorem actual1151 (r : LabelGraph.Row) (hr : r ∈ rows1151) : r ∈ blockRows := by
  rw [src1151] at hr
  exact chunk19200 (mem_slice rfl hr)

private theorem src1152 : rows1152 = (r019200.drop 119).take 9 ++ (r019328.drop 0).take 6 := by decide +kernel
theorem actual1152 (r : LabelGraph.Row) (hr : r ∈ rows1152) : r ∈ blockRows := by
  rw [src1152] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk19200 (mem_slice rfl h)) (fun h => chunk19328 (mem_slice rfl h))

private theorem src1153 : rows1153 = (r019328.drop 6).take 15 := by decide +kernel
theorem actual1153 (r : LabelGraph.Row) (hr : r ∈ rows1153) : r ∈ blockRows := by
  rw [src1153] at hr
  exact chunk19328 (mem_slice rfl hr)

private theorem src1154 : rows1154 = (r019328.drop 21).take 15 := by decide +kernel
theorem actual1154 (r : LabelGraph.Row) (hr : r ∈ rows1154) : r ∈ blockRows := by
  rw [src1154] at hr
  exact chunk19328 (mem_slice rfl hr)

private theorem src1155 : rows1155 = (r019328.drop 36).take 11 := by decide +kernel
theorem actual1155 (r : LabelGraph.Row) (hr : r ∈ rows1155) : r ∈ blockRows := by
  rw [src1155] at hr
  exact chunk19328 (mem_slice rfl hr)

private theorem src1156 : rows1156 = (r019328.drop 47).take 17 := by decide +kernel
theorem actual1156 (r : LabelGraph.Row) (hr : r ∈ rows1156) : r ∈ blockRows := by
  rw [src1156] at hr
  exact chunk19328 (mem_slice rfl hr)

private theorem src1157 : rows1157 = (r019328.drop 64).take 15 := by decide +kernel
theorem actual1157 (r : LabelGraph.Row) (hr : r ∈ rows1157) : r ∈ blockRows := by
  rw [src1157] at hr
  exact chunk19328 (mem_slice rfl hr)

private theorem src1158 : rows1158 = (r019328.drop 79).take 15 := by decide +kernel
theorem actual1158 (r : LabelGraph.Row) (hr : r ∈ rows1158) : r ∈ blockRows := by
  rw [src1158] at hr
  exact chunk19328 (mem_slice rfl hr)

private theorem src1159 : rows1159 = (r019328.drop 94).take 15 := by decide +kernel
theorem actual1159 (r : LabelGraph.Row) (hr : r ∈ rows1159) : r ∈ blockRows := by
  rw [src1159] at hr
  exact chunk19328 (mem_slice rfl hr)

private theorem src1160 : rows1160 = (r019328.drop 109).take 15 := by decide +kernel
theorem actual1160 (r : LabelGraph.Row) (hr : r ∈ rows1160) : r ∈ blockRows := by
  rw [src1160] at hr
  exact chunk19328 (mem_slice rfl hr)

private theorem src1161 : rows1161 = (r019328.drop 124).take 4 ++ (r019456.drop 0).take 7 := by decide +kernel
theorem actual1161 (r : LabelGraph.Row) (hr : r ∈ rows1161) : r ∈ blockRows := by
  rw [src1161] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk19328 (mem_slice rfl h)) (fun h => chunk19456 (mem_slice rfl h))

private theorem src1162 : rows1162 = (r019456.drop 7).take 12 := by decide +kernel
theorem actual1162 (r : LabelGraph.Row) (hr : r ∈ rows1162) : r ∈ blockRows := by
  rw [src1162] at hr
  exact chunk19456 (mem_slice rfl hr)

private theorem src1163 : rows1163 = (r019456.drop 19).take 15 := by decide +kernel
theorem actual1163 (r : LabelGraph.Row) (hr : r ∈ rows1163) : r ∈ blockRows := by
  rw [src1163] at hr
  exact chunk19456 (mem_slice rfl hr)

private theorem src1164 : rows1164 = (r019456.drop 34).take 15 := by decide +kernel
theorem actual1164 (r : LabelGraph.Row) (hr : r ∈ rows1164) : r ∈ blockRows := by
  rw [src1164] at hr
  exact chunk19456 (mem_slice rfl hr)

private theorem src2337 : rows2337 = (r036224.drop 85).take 15 := by decide +kernel
theorem actual2337 (r : LabelGraph.Row) (hr : r ∈ rows2337) : r ∈ blockRows := by
  rw [src2337] at hr
  exact chunk36224 (mem_slice rfl hr)

private theorem src2338 : rows2338 = (r036224.drop 100).take 15 := by decide +kernel
theorem actual2338 (r : LabelGraph.Row) (hr : r ∈ rows2338) : r ∈ blockRows := by
  rw [src2338] at hr
  exact chunk36224 (mem_slice rfl hr)

private theorem src2339 : rows2339 = (r036224.drop 115).take 12 := by decide +kernel
theorem actual2339 (r : LabelGraph.Row) (hr : r ∈ rows2339) : r ∈ blockRows := by
  rw [src2339] at hr
  exact chunk36224 (mem_slice rfl hr)

private theorem src2340 : rows2340 = (r036224.drop 127).take 1 ++ (r036352.drop 0).take 10 := by decide +kernel
theorem actual2340 (r : LabelGraph.Row) (hr : r ∈ rows2340) : r ∈ blockRows := by
  rw [src2340] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk36224 (mem_slice rfl h)) (fun h => chunk36352 (mem_slice rfl h))

private theorem src2341 : rows2341 = (r036352.drop 10).take 15 := by decide +kernel
theorem actual2341 (r : LabelGraph.Row) (hr : r ∈ rows2341) : r ∈ blockRows := by
  rw [src2341] at hr
  exact chunk36352 (mem_slice rfl hr)

private theorem src2342 : rows2342 = (r036352.drop 25).take 15 := by decide +kernel
theorem actual2342 (r : LabelGraph.Row) (hr : r ∈ rows2342) : r ∈ blockRows := by
  rw [src2342] at hr
  exact chunk36352 (mem_slice rfl hr)

private theorem src2343 : rows2343 = (r036352.drop 40).take 15 := by decide +kernel
theorem actual2343 (r : LabelGraph.Row) (hr : r ∈ rows2343) : r ∈ blockRows := by
  rw [src2343] at hr
  exact chunk36352 (mem_slice rfl hr)

private theorem src2344 : rows2344 = (r036352.drop 55).take 15 := by decide +kernel
theorem actual2344 (r : LabelGraph.Row) (hr : r ∈ rows2344) : r ∈ blockRows := by
  rw [src2344] at hr
  exact chunk36352 (mem_slice rfl hr)

private theorem src2345 : rows2345 = (r036352.drop 70).take 17 := by decide +kernel
theorem actual2345 (r : LabelGraph.Row) (hr : r ∈ rows2345) : r ∈ blockRows := by
  rw [src2345] at hr
  exact chunk36352 (mem_slice rfl hr)

private theorem src2346 : rows2346 = (r036352.drop 87).take 11 := by decide +kernel
theorem actual2346 (r : LabelGraph.Row) (hr : r ∈ rows2346) : r ∈ blockRows := by
  rw [src2346] at hr
  exact chunk36352 (mem_slice rfl hr)

private theorem src2347 : rows2347 = (r036352.drop 98).take 15 := by decide +kernel
theorem actual2347 (r : LabelGraph.Row) (hr : r ∈ rows2347) : r ∈ blockRows := by
  rw [src2347] at hr
  exact chunk36352 (mem_slice rfl hr)

private theorem src2348 : rows2348 = (r036352.drop 113).take 15 := by decide +kernel
theorem actual2348 (r : LabelGraph.Row) (hr : r ∈ rows2348) : r ∈ blockRows := by
  rw [src2348] at hr
  exact chunk36352 (mem_slice rfl hr)

private theorem src2349 : rows2349 = (r036480.drop 0).take 15 := by decide +kernel
theorem actual2349 (r : LabelGraph.Row) (hr : r ∈ rows2349) : r ∈ blockRows := by
  rw [src2349] at hr
  exact chunk36480 (mem_slice rfl hr)

private theorem src2350 : rows2350 = (r036480.drop 15).take 15 := by decide +kernel
theorem actual2350 (r : LabelGraph.Row) (hr : r ∈ rows2350) : r ∈ blockRows := by
  rw [src2350] at hr
  exact chunk36480 (mem_slice rfl hr)

private theorem src2351 : rows2351 = (r036480.drop 30).take 12 := by decide +kernel
theorem actual2351 (r : LabelGraph.Row) (hr : r ∈ rows2351) : r ∈ blockRows := by
  rw [src2351] at hr
  exact chunk36480 (mem_slice rfl hr)

private theorem src2352 : rows2352 = (r036480.drop 42).take 15 := by decide +kernel
theorem actual2352 (r : LabelGraph.Row) (hr : r ∈ rows2352) : r ∈ blockRows := by
  rw [src2352] at hr
  exact chunk36480 (mem_slice rfl hr)

private theorem src2353 : rows2353 = (r036480.drop 57).take 11 := by decide +kernel
theorem actual2353 (r : LabelGraph.Row) (hr : r ∈ rows2353) : r ∈ blockRows := by
  rw [src2353] at hr
  exact chunk36480 (mem_slice rfl hr)

private theorem src2354 : rows2354 = (r036480.drop 68).take 15 := by decide +kernel
theorem actual2354 (r : LabelGraph.Row) (hr : r ∈ rows2354) : r ∈ blockRows := by
  rw [src2354] at hr
  exact chunk36480 (mem_slice rfl hr)

private theorem src2355 : rows2355 = (r036480.drop 83).take 18 := by decide +kernel
theorem actual2355 (r : LabelGraph.Row) (hr : r ∈ rows2355) : r ∈ blockRows := by
  rw [src2355] at hr
  exact chunk36480 (mem_slice rfl hr)

private theorem src2356 : rows2356 = (r036480.drop 101).take 12 := by decide +kernel
theorem actual2356 (r : LabelGraph.Row) (hr : r ∈ rows2356) : r ∈ blockRows := by
  rw [src2356] at hr
  exact chunk36480 (mem_slice rfl hr)

private theorem src2357 : rows2357 = (r036480.drop 113).take 15 := by decide +kernel
theorem actual2357 (r : LabelGraph.Row) (hr : r ∈ rows2357) : r ∈ blockRows := by
  rw [src2357] at hr
  exact chunk36480 (mem_slice rfl hr)

theorem refl1144 : ∀ r ∈ rows1144, ∃ q ∈ rows2357, MirrorRow r q :=
  reflectRow_reached rows1144 rows2357 (by decide +kernel)

theorem refl1145 : ∀ r ∈ rows1145, ∃ q ∈ rows2356, MirrorRow r q :=
  reflectRow_reached rows1145 rows2356 (by decide +kernel)

theorem refl1146 : ∀ r ∈ rows1146, ∃ q ∈ rows2355, MirrorRow r q :=
  reflectRow_reached rows1146 rows2355 (by decide +kernel)

theorem refl1147 : ∀ r ∈ rows1147, ∃ q ∈ rows2354, MirrorRow r q :=
  reflectRow_reached rows1147 rows2354 (by decide +kernel)

theorem refl1148 : ∀ r ∈ rows1148, ∃ q ∈ rows2353, MirrorRow r q :=
  reflectRow_reached rows1148 rows2353 (by decide +kernel)

theorem refl1149 : ∀ r ∈ rows1149, ∃ q ∈ rows2352, MirrorRow r q :=
  reflectRow_reached rows1149 rows2352 (by decide +kernel)

theorem refl1150 : ∀ r ∈ rows1150, ∃ q ∈ rows2351, MirrorRow r q :=
  reflectRow_reached rows1150 rows2351 (by decide +kernel)

theorem refl1151 : ∀ r ∈ rows1151, ∃ q ∈ rows2350, MirrorRow r q :=
  reflectRow_reached rows1151 rows2350 (by decide +kernel)

theorem refl1152 : ∀ r ∈ rows1152, ∃ q ∈ rows2349, MirrorRow r q :=
  reflectRow_reached rows1152 rows2349 (by decide +kernel)

theorem refl1153 : ∀ r ∈ rows1153, ∃ q ∈ rows2348, MirrorRow r q :=
  reflectRow_reached rows1153 rows2348 (by decide +kernel)

theorem refl1154 : ∀ r ∈ rows1154, ∃ q ∈ rows2347, MirrorRow r q :=
  reflectRow_reached rows1154 rows2347 (by decide +kernel)

theorem refl1155 : ∀ r ∈ rows1155, ∃ q ∈ rows2346, MirrorRow r q :=
  reflectRow_reached rows1155 rows2346 (by decide +kernel)

theorem refl1156 : ∀ r ∈ rows1156, ∃ q ∈ rows2345, MirrorRow r q :=
  reflectRow_reached rows1156 rows2345 (by decide +kernel)

theorem refl1157 : ∀ r ∈ rows1157, ∃ q ∈ rows2344, MirrorRow r q :=
  reflectRow_reached rows1157 rows2344 (by decide +kernel)

theorem refl1158 : ∀ r ∈ rows1158, ∃ q ∈ rows2343, MirrorRow r q :=
  reflectRow_reached rows1158 rows2343 (by decide +kernel)

theorem refl1159 : ∀ r ∈ rows1159, ∃ q ∈ rows2342, MirrorRow r q :=
  reflectRow_reached rows1159 rows2342 (by decide +kernel)

theorem refl1160 : ∀ r ∈ rows1160, ∃ q ∈ rows2341, MirrorRow r q :=
  reflectRow_reached rows1160 rows2341 (by decide +kernel)

theorem refl1161 : ∀ r ∈ rows1161, ∃ q ∈ rows2340, MirrorRow r q :=
  reflectRow_reached rows1161 rows2340 (by decide +kernel)

theorem refl1162 : ∀ r ∈ rows1162, ∃ q ∈ rows2339, MirrorRow r q :=
  reflectRow_reached rows1162 rows2339 (by decide +kernel)

theorem refl1163 : ∀ r ∈ rows1163, ∃ q ∈ rows2338, MirrorRow r q :=
  reflectRow_reached rows1163 rows2338 (by decide +kernel)

theorem refl1164 : ∀ r ∈ rows1164, ∃ q ∈ rows2337, MirrorRow r q :=
  reflectRow_reached rows1164 rows2337 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1144 : RangePair 1144 1145 :=
  onePair 1144 (pair_covered ret_all_complete scope ranks1144 linked (by decide +kernel) 1144 22 (by decide)
    rows1144 rows2357 actual1144 actual2357 refl1144 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1144))

private theorem pair1145 : RangePair 1145 1146 :=
  onePair 1145 (pair_covered ret_all_complete scope ranks1145 linked (by decide +kernel) 1145 22 (by decide)
    rows1145 rows2356 actual1145 actual2356 refl1145 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1145))

private theorem pair1146 : RangePair 1146 1147 :=
  onePair 1146 (pair_covered ret_all_complete scope ranks1146 linked (by decide +kernel) 1146 22 (by decide)
    rows1146 rows2355 actual1146 actual2355 refl1146 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1146))

private theorem pair1147 : RangePair 1147 1148 :=
  onePair 1147 (pair_covered ret_all_complete scope ranks1147 linked (by decide +kernel) 1147 22 (by decide)
    rows1147 rows2354 actual1147 actual2354 refl1147 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1147))

private theorem pair1148 : RangePair 1148 1149 :=
  onePair 1148 (pair_covered ret_all_complete scope ranks1148 linked (by decide +kernel) 1148 22 (by decide)
    rows1148 rows2353 actual1148 actual2353 refl1148 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1148))

private theorem pair1149 : RangePair 1149 1150 :=
  onePair 1149 (pair_covered ret_all_complete scope ranks1149 linked (by decide +kernel) 1149 22 (by decide)
    rows1149 rows2352 actual1149 actual2352 refl1149 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1149))

private theorem pair1150 : RangePair 1150 1151 :=
  onePair 1150 (pair_covered ret_all_complete scope ranks1150 linked (by decide +kernel) 1150 22 (by decide)
    rows1150 rows2351 actual1150 actual2351 refl1150 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1150))

private theorem pair1151 : RangePair 1151 1152 :=
  onePair 1151 (pair_covered ret_all_complete scope ranks1151 linked (by decide +kernel) 1151 22 (by decide)
    rows1151 rows2350 actual1151 actual2350 refl1151 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1151))

private theorem pair1152 : RangePair 1152 1153 :=
  onePair 1152 (pair_covered ret_all_complete scope ranks1152 linked (by decide +kernel) 1152 22 (by decide)
    rows1152 rows2349 actual1152 actual2349 refl1152 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1152))

private theorem pair1153 : RangePair 1153 1154 :=
  onePair 1153 (pair_covered ret_all_complete scope ranks1153 linked (by decide +kernel) 1153 22 (by decide)
    rows1153 rows2348 actual1153 actual2348 refl1153 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1153))

private theorem pair1154 : RangePair 1154 1155 :=
  onePair 1154 (pair_covered ret_all_complete scope ranks1154 linked (by decide +kernel) 1154 22 (by decide)
    rows1154 rows2347 actual1154 actual2347 refl1154 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1154))

private theorem pair1155 : RangePair 1155 1156 :=
  onePair 1155 (pair_covered ret_all_complete scope ranks1155 linked (by decide +kernel) 1155 22 (by decide)
    rows1155 rows2346 actual1155 actual2346 refl1155 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1155))

private theorem pair1156 : RangePair 1156 1157 :=
  onePair 1156 (pair_covered ret_all_complete scope ranks1156 linked (by decide +kernel) 1156 22 (by decide)
    rows1156 rows2345 actual1156 actual2345 refl1156 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1156))

private theorem pair1157 : RangePair 1157 1158 :=
  onePair 1157 (pair_covered ret_all_complete scope ranks1157 linked (by decide +kernel) 1157 22 (by decide)
    rows1157 rows2344 actual1157 actual2344 refl1157 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1157))

private theorem pair1158 : RangePair 1158 1159 :=
  onePair 1158 (pair_covered ret_all_complete scope ranks1158 linked (by decide +kernel) 1158 22 (by decide)
    rows1158 rows2343 actual1158 actual2343 refl1158 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1158))

private theorem pair1159 : RangePair 1159 1160 :=
  onePair 1159 (pair_covered ret_all_complete scope ranks1159 linked (by decide +kernel) 1159 22 (by decide)
    rows1159 rows2342 actual1159 actual2342 refl1159 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1159))

private theorem pair1160 : RangePair 1160 1161 :=
  onePair 1160 (pair_covered ret_all_complete scope ranks1160 linked (by decide +kernel) 1160 22 (by decide)
    rows1160 rows2341 actual1160 actual2341 refl1160 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1160))

private theorem pair1161 : RangePair 1161 1162 :=
  onePair 1161 (pair_covered ret_all_complete scope ranks1161 linked (by decide +kernel) 1161 22 (by decide)
    rows1161 rows2340 actual1161 actual2340 refl1161 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1161))

private theorem pair1162 : RangePair 1162 1163 :=
  onePair 1162 (pair_covered ret_all_complete scope ranks1162 linked (by decide +kernel) 1162 22 (by decide)
    rows1162 rows2339 actual1162 actual2339 refl1162 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1162))

private theorem pair1163 : RangePair 1163 1164 :=
  onePair 1163 (pair_covered ret_all_complete scope ranks1163 linked (by decide +kernel) 1163 22 (by decide)
    rows1163 rows2338 actual1163 actual2338 refl1163 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1163))

private theorem pair1164 : RangePair 1164 1165 :=
  onePair 1164 (pair_covered ret_all_complete scope ranks1164 linked (by decide +kernel) 1164 22 (by decide)
    rows1164 rows2337 actual1164 actual2337 refl1164 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1164))

theorem complete : RangePair 1144 1165 := 
  (joinPair (joinPair (joinPair (joinPair pair1144 pair1145) (joinPair pair1146 (joinPair pair1147 pair1148))) (joinPair (joinPair pair1149 pair1150) (joinPair pair1151 (joinPair pair1152 pair1153)))) (joinPair (joinPair (joinPair pair1154 pair1155) (joinPair pair1156 (joinPair pair1157 pair1158))) (joinPair (joinPair pair1159 (joinPair pair1160 pair1161)) (joinPair pair1162 (joinPair pair1163 pair1164)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1144_1165
