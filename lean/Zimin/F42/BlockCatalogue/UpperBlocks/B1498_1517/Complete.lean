import Zimin.F42.BlockCatalogue.UpperBlocks.B1498_1517.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1498_1517
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk24192 {r : LabelGraph.Row} (h : r ∈ r024192) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk24320 {r : LabelGraph.Row} (h : r ∈ r024320) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk24448 {r : LabelGraph.Row} (h : r ∈ r024448) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk31232 {r : LabelGraph.Row} (h : r ∈ r031232) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk31360 {r : LabelGraph.Row} (h : r ∈ r031360) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk31488 {r : LabelGraph.Row} (h : r ∈ r031488) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1498 : rows1498 = (r024192.drop 18).take 14 := by decide +kernel
theorem actual1498 (r : LabelGraph.Row) (hr : r ∈ rows1498) : r ∈ blockRows := by
  rw [src1498] at hr
  exact chunk24192 (mem_slice rfl hr)

private theorem src1499 : rows1499 = (r024192.drop 32).take 11 := by decide +kernel
theorem actual1499 (r : LabelGraph.Row) (hr : r ∈ rows1499) : r ∈ blockRows := by
  rw [src1499] at hr
  exact chunk24192 (mem_slice rfl hr)

private theorem src1500 : rows1500 = (r024192.drop 43).take 15 := by decide +kernel
theorem actual1500 (r : LabelGraph.Row) (hr : r ∈ rows1500) : r ∈ blockRows := by
  rw [src1500] at hr
  exact chunk24192 (mem_slice rfl hr)

private theorem src1501 : rows1501 = (r024192.drop 58).take 16 := by decide +kernel
theorem actual1501 (r : LabelGraph.Row) (hr : r ∈ rows1501) : r ∈ blockRows := by
  rw [src1501] at hr
  exact chunk24192 (mem_slice rfl hr)

private theorem src1502 : rows1502 = (r024192.drop 74).take 23 := by decide +kernel
theorem actual1502 (r : LabelGraph.Row) (hr : r ∈ rows1502) : r ∈ blockRows := by
  rw [src1502] at hr
  exact chunk24192 (mem_slice rfl hr)

private theorem src1503 : rows1503 = (r024192.drop 97).take 13 := by decide +kernel
theorem actual1503 (r : LabelGraph.Row) (hr : r ∈ rows1503) : r ∈ blockRows := by
  rw [src1503] at hr
  exact chunk24192 (mem_slice rfl hr)

private theorem src1504 : rows1504 = (r024192.drop 110).take 16 := by decide +kernel
theorem actual1504 (r : LabelGraph.Row) (hr : r ∈ rows1504) : r ∈ blockRows := by
  rw [src1504] at hr
  exact chunk24192 (mem_slice rfl hr)

private theorem src1505 : rows1505 = (r024192.drop 126).take 2 ++ (r024320.drop 0).take 21 := by decide +kernel
theorem actual1505 (r : LabelGraph.Row) (hr : r ∈ rows1505) : r ∈ blockRows := by
  rw [src1505] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk24192 (mem_slice rfl h)) (fun h => chunk24320 (mem_slice rfl h))

private theorem src1506 : rows1506 = (r024320.drop 21).take 13 := by decide +kernel
theorem actual1506 (r : LabelGraph.Row) (hr : r ∈ rows1506) : r ∈ blockRows := by
  rw [src1506] at hr
  exact chunk24320 (mem_slice rfl hr)

private theorem src1507 : rows1507 = (r024320.drop 34).take 16 := by decide +kernel
theorem actual1507 (r : LabelGraph.Row) (hr : r ∈ rows1507) : r ∈ blockRows := by
  rw [src1507] at hr
  exact chunk24320 (mem_slice rfl hr)

private theorem src1508 : rows1508 = (r024320.drop 50).take 23 := by decide +kernel
theorem actual1508 (r : LabelGraph.Row) (hr : r ∈ rows1508) : r ∈ blockRows := by
  rw [src1508] at hr
  exact chunk24320 (mem_slice rfl hr)

private theorem src1509 : rows1509 = (r024320.drop 73).take 13 := by decide +kernel
theorem actual1509 (r : LabelGraph.Row) (hr : r ∈ rows1509) : r ∈ blockRows := by
  rw [src1509] at hr
  exact chunk24320 (mem_slice rfl hr)

private theorem src1510 : rows1510 = (r024320.drop 86).take 16 := by decide +kernel
theorem actual1510 (r : LabelGraph.Row) (hr : r ∈ rows1510) : r ∈ blockRows := by
  rw [src1510] at hr
  exact chunk24320 (mem_slice rfl hr)

private theorem src1511 : rows1511 = (r024320.drop 102).take 23 := by decide +kernel
theorem actual1511 (r : LabelGraph.Row) (hr : r ∈ rows1511) : r ∈ blockRows := by
  rw [src1511] at hr
  exact chunk24320 (mem_slice rfl hr)

private theorem src1512 : rows1512 = (r024320.drop 125).take 3 ++ (r024448.drop 0).take 10 := by decide +kernel
theorem actual1512 (r : LabelGraph.Row) (hr : r ∈ rows1512) : r ∈ blockRows := by
  rw [src1512] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk24320 (mem_slice rfl h)) (fun h => chunk24448 (mem_slice rfl h))

private theorem src1513 : rows1513 = (r024448.drop 10).take 14 := by decide +kernel
theorem actual1513 (r : LabelGraph.Row) (hr : r ∈ rows1513) : r ∈ blockRows := by
  rw [src1513] at hr
  exact chunk24448 (mem_slice rfl hr)

private theorem src1514 : rows1514 = (r024448.drop 24).take 14 := by decide +kernel
theorem actual1514 (r : LabelGraph.Row) (hr : r ∈ rows1514) : r ∈ blockRows := by
  rw [src1514] at hr
  exact chunk24448 (mem_slice rfl hr)

private theorem src1515 : rows1515 = (r024448.drop 38).take 14 := by decide +kernel
theorem actual1515 (r : LabelGraph.Row) (hr : r ∈ rows1515) : r ∈ blockRows := by
  rw [src1515] at hr
  exact chunk24448 (mem_slice rfl hr)

private theorem src1516 : rows1516 = (r024448.drop 52).take 14 := by decide +kernel
theorem actual1516 (r : LabelGraph.Row) (hr : r ∈ rows1516) : r ∈ blockRows := by
  rw [src1516] at hr
  exact chunk24448 (mem_slice rfl hr)

private theorem src1985 : rows1985 = (r031232.drop 68).take 14 := by decide +kernel
theorem actual1985 (r : LabelGraph.Row) (hr : r ∈ rows1985) : r ∈ blockRows := by
  rw [src1985] at hr
  exact chunk31232 (mem_slice rfl hr)

private theorem src1986 : rows1986 = (r031232.drop 82).take 14 := by decide +kernel
theorem actual1986 (r : LabelGraph.Row) (hr : r ∈ rows1986) : r ∈ blockRows := by
  rw [src1986] at hr
  exact chunk31232 (mem_slice rfl hr)

private theorem src1987 : rows1987 = (r031232.drop 96).take 14 := by decide +kernel
theorem actual1987 (r : LabelGraph.Row) (hr : r ∈ rows1987) : r ∈ blockRows := by
  rw [src1987] at hr
  exact chunk31232 (mem_slice rfl hr)

private theorem src1988 : rows1988 = (r031232.drop 110).take 14 := by decide +kernel
theorem actual1988 (r : LabelGraph.Row) (hr : r ∈ rows1988) : r ∈ blockRows := by
  rw [src1988] at hr
  exact chunk31232 (mem_slice rfl hr)

private theorem src1989 : rows1989 = (r031232.drop 124).take 4 ++ (r031360.drop 0).take 9 := by decide +kernel
theorem actual1989 (r : LabelGraph.Row) (hr : r ∈ rows1989) : r ∈ blockRows := by
  rw [src1989] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk31232 (mem_slice rfl h)) (fun h => chunk31360 (mem_slice rfl h))

private theorem src1990 : rows1990 = (r031360.drop 9).take 23 := by decide +kernel
theorem actual1990 (r : LabelGraph.Row) (hr : r ∈ rows1990) : r ∈ blockRows := by
  rw [src1990] at hr
  exact chunk31360 (mem_slice rfl hr)

private theorem src1991 : rows1991 = (r031360.drop 32).take 16 := by decide +kernel
theorem actual1991 (r : LabelGraph.Row) (hr : r ∈ rows1991) : r ∈ blockRows := by
  rw [src1991] at hr
  exact chunk31360 (mem_slice rfl hr)

private theorem src1992 : rows1992 = (r031360.drop 48).take 13 := by decide +kernel
theorem actual1992 (r : LabelGraph.Row) (hr : r ∈ rows1992) : r ∈ blockRows := by
  rw [src1992] at hr
  exact chunk31360 (mem_slice rfl hr)

private theorem src1993 : rows1993 = (r031360.drop 61).take 23 := by decide +kernel
theorem actual1993 (r : LabelGraph.Row) (hr : r ∈ rows1993) : r ∈ blockRows := by
  rw [src1993] at hr
  exact chunk31360 (mem_slice rfl hr)

private theorem src1994 : rows1994 = (r031360.drop 84).take 16 := by decide +kernel
theorem actual1994 (r : LabelGraph.Row) (hr : r ∈ rows1994) : r ∈ blockRows := by
  rw [src1994] at hr
  exact chunk31360 (mem_slice rfl hr)

private theorem src1995 : rows1995 = (r031360.drop 100).take 13 := by decide +kernel
theorem actual1995 (r : LabelGraph.Row) (hr : r ∈ rows1995) : r ∈ blockRows := by
  rw [src1995] at hr
  exact chunk31360 (mem_slice rfl hr)

private theorem src1996 : rows1996 = (r031360.drop 113).take 15 ++ (r031488.drop 0).take 8 := by decide +kernel
theorem actual1996 (r : LabelGraph.Row) (hr : r ∈ rows1996) : r ∈ blockRows := by
  rw [src1996] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk31360 (mem_slice rfl h)) (fun h => chunk31488 (mem_slice rfl h))

private theorem src1997 : rows1997 = (r031488.drop 8).take 16 := by decide +kernel
theorem actual1997 (r : LabelGraph.Row) (hr : r ∈ rows1997) : r ∈ blockRows := by
  rw [src1997] at hr
  exact chunk31488 (mem_slice rfl hr)

private theorem src1998 : rows1998 = (r031488.drop 24).take 13 := by decide +kernel
theorem actual1998 (r : LabelGraph.Row) (hr : r ∈ rows1998) : r ∈ blockRows := by
  rw [src1998] at hr
  exact chunk31488 (mem_slice rfl hr)

private theorem src1999 : rows1999 = (r031488.drop 37).take 23 := by decide +kernel
theorem actual1999 (r : LabelGraph.Row) (hr : r ∈ rows1999) : r ∈ blockRows := by
  rw [src1999] at hr
  exact chunk31488 (mem_slice rfl hr)

private theorem src2000 : rows2000 = (r031488.drop 60).take 16 := by decide +kernel
theorem actual2000 (r : LabelGraph.Row) (hr : r ∈ rows2000) : r ∈ blockRows := by
  rw [src2000] at hr
  exact chunk31488 (mem_slice rfl hr)

private theorem src2001 : rows2001 = (r031488.drop 76).take 15 := by decide +kernel
theorem actual2001 (r : LabelGraph.Row) (hr : r ∈ rows2001) : r ∈ blockRows := by
  rw [src2001] at hr
  exact chunk31488 (mem_slice rfl hr)

private theorem src2002 : rows2002 = (r031488.drop 91).take 11 := by decide +kernel
theorem actual2002 (r : LabelGraph.Row) (hr : r ∈ rows2002) : r ∈ blockRows := by
  rw [src2002] at hr
  exact chunk31488 (mem_slice rfl hr)

private theorem src2003 : rows2003 = (r031488.drop 102).take 14 := by decide +kernel
theorem actual2003 (r : LabelGraph.Row) (hr : r ∈ rows2003) : r ∈ blockRows := by
  rw [src2003] at hr
  exact chunk31488 (mem_slice rfl hr)

theorem refl1498 : ∀ r ∈ rows1498, ∃ q ∈ rows2003, MirrorRow r q :=
  reflectRow_reached rows1498 rows2003 (by decide +kernel)

theorem refl1499 : ∀ r ∈ rows1499, ∃ q ∈ rows2002, MirrorRow r q :=
  reflectRow_reached rows1499 rows2002 (by decide +kernel)

theorem refl1500 : ∀ r ∈ rows1500, ∃ q ∈ rows2001, MirrorRow r q :=
  reflectRow_reached rows1500 rows2001 (by decide +kernel)

theorem refl1501 : ∀ r ∈ rows1501, ∃ q ∈ rows2000, MirrorRow r q :=
  reflectRow_reached rows1501 rows2000 (by decide +kernel)

theorem refl1502 : ∀ r ∈ rows1502, ∃ q ∈ rows1999, MirrorRow r q :=
  reflectRow_reached rows1502 rows1999 (by decide +kernel)

theorem refl1503 : ∀ r ∈ rows1503, ∃ q ∈ rows1998, MirrorRow r q :=
  reflectRow_reached rows1503 rows1998 (by decide +kernel)

theorem refl1504 : ∀ r ∈ rows1504, ∃ q ∈ rows1997, MirrorRow r q :=
  reflectRow_reached rows1504 rows1997 (by decide +kernel)

theorem refl1505 : ∀ r ∈ rows1505, ∃ q ∈ rows1996, MirrorRow r q :=
  reflectRow_reached rows1505 rows1996 (by decide +kernel)

theorem refl1506 : ∀ r ∈ rows1506, ∃ q ∈ rows1995, MirrorRow r q :=
  reflectRow_reached rows1506 rows1995 (by decide +kernel)

theorem refl1507 : ∀ r ∈ rows1507, ∃ q ∈ rows1994, MirrorRow r q :=
  reflectRow_reached rows1507 rows1994 (by decide +kernel)

theorem refl1508 : ∀ r ∈ rows1508, ∃ q ∈ rows1993, MirrorRow r q :=
  reflectRow_reached rows1508 rows1993 (by decide +kernel)

theorem refl1509 : ∀ r ∈ rows1509, ∃ q ∈ rows1992, MirrorRow r q :=
  reflectRow_reached rows1509 rows1992 (by decide +kernel)

theorem refl1510 : ∀ r ∈ rows1510, ∃ q ∈ rows1991, MirrorRow r q :=
  reflectRow_reached rows1510 rows1991 (by decide +kernel)

theorem refl1511 : ∀ r ∈ rows1511, ∃ q ∈ rows1990, MirrorRow r q :=
  reflectRow_reached rows1511 rows1990 (by decide +kernel)

theorem refl1512 : ∀ r ∈ rows1512, ∃ q ∈ rows1989, MirrorRow r q :=
  reflectRow_reached rows1512 rows1989 (by decide +kernel)

theorem refl1513 : ∀ r ∈ rows1513, ∃ q ∈ rows1988, MirrorRow r q :=
  reflectRow_reached rows1513 rows1988 (by decide +kernel)

theorem refl1514 : ∀ r ∈ rows1514, ∃ q ∈ rows1987, MirrorRow r q :=
  reflectRow_reached rows1514 rows1987 (by decide +kernel)

theorem refl1515 : ∀ r ∈ rows1515, ∃ q ∈ rows1986, MirrorRow r q :=
  reflectRow_reached rows1515 rows1986 (by decide +kernel)

theorem refl1516 : ∀ r ∈ rows1516, ∃ q ∈ rows1985, MirrorRow r q :=
  reflectRow_reached rows1516 rows1985 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1498 : RangePair 1498 1499 :=
  onePair 1498 (pair_covered ret_all_complete scope ranks1498 linked (by decide +kernel) 1498 22 (by decide)
    rows1498 rows2003 actual1498 actual2003 refl1498 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1498))

private theorem pair1499 : RangePair 1499 1500 :=
  onePair 1499 (pair_covered ret_all_complete scope ranks1499 linked (by decide +kernel) 1499 22 (by decide)
    rows1499 rows2002 actual1499 actual2002 refl1499 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1499))

private theorem pair1500 : RangePair 1500 1501 :=
  onePair 1500 (pair_covered ret_all_complete scope ranks1500 linked (by decide +kernel) 1500 22 (by decide)
    rows1500 rows2001 actual1500 actual2001 refl1500 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1500))

private theorem pair1501 : RangePair 1501 1502 :=
  onePair 1501 (pair_covered ret_all_complete scope ranks1501 linked (by decide +kernel) 1501 22 (by decide)
    rows1501 rows2000 actual1501 actual2000 refl1501 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1501))

private theorem pair1502 : RangePair 1502 1503 :=
  onePair 1502 (pair_covered ret_all_complete scope ranks1502 linked (by decide +kernel) 1502 22 (by decide)
    rows1502 rows1999 actual1502 actual1999 refl1502 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1502))

private theorem pair1503 : RangePair 1503 1504 :=
  onePair 1503 (pair_covered ret_all_complete scope ranks1503 linked (by decide +kernel) 1503 22 (by decide)
    rows1503 rows1998 actual1503 actual1998 refl1503 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1503))

private theorem pair1504 : RangePair 1504 1505 :=
  onePair 1504 (pair_covered ret_all_complete scope ranks1504 linked (by decide +kernel) 1504 22 (by decide)
    rows1504 rows1997 actual1504 actual1997 refl1504 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1504))

private theorem pair1505 : RangePair 1505 1506 :=
  onePair 1505 (pair_covered ret_all_complete scope ranks1505 linked (by decide +kernel) 1505 22 (by decide)
    rows1505 rows1996 actual1505 actual1996 refl1505 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1505))

private theorem pair1506 : RangePair 1506 1507 :=
  onePair 1506 (pair_covered ret_all_complete scope ranks1506 linked (by decide +kernel) 1506 22 (by decide)
    rows1506 rows1995 actual1506 actual1995 refl1506 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1506))

private theorem pair1507 : RangePair 1507 1508 :=
  onePair 1507 (pair_covered ret_all_complete scope ranks1507 linked (by decide +kernel) 1507 22 (by decide)
    rows1507 rows1994 actual1507 actual1994 refl1507 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1507))

private theorem pair1508 : RangePair 1508 1509 :=
  onePair 1508 (pair_covered ret_all_complete scope ranks1508 linked (by decide +kernel) 1508 22 (by decide)
    rows1508 rows1993 actual1508 actual1993 refl1508 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1508))

private theorem pair1509 : RangePair 1509 1510 :=
  onePair 1509 (pair_covered ret_all_complete scope ranks1509 linked (by decide +kernel) 1509 22 (by decide)
    rows1509 rows1992 actual1509 actual1992 refl1509 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1509))

private theorem pair1510 : RangePair 1510 1511 :=
  onePair 1510 (pair_covered ret_all_complete scope ranks1510 linked (by decide +kernel) 1510 22 (by decide)
    rows1510 rows1991 actual1510 actual1991 refl1510 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1510))

private theorem pair1511 : RangePair 1511 1512 :=
  onePair 1511 (pair_covered ret_all_complete scope ranks1511 linked (by decide +kernel) 1511 22 (by decide)
    rows1511 rows1990 actual1511 actual1990 refl1511 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1511))

private theorem pair1512 : RangePair 1512 1513 :=
  onePair 1512 (pair_covered ret_all_complete scope ranks1512 linked (by decide +kernel) 1512 22 (by decide)
    rows1512 rows1989 actual1512 actual1989 refl1512 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1512))

private theorem pair1513 : RangePair 1513 1514 :=
  onePair 1513 (pair_covered ret_all_complete scope ranks1513 linked (by decide +kernel) 1513 22 (by decide)
    rows1513 rows1988 actual1513 actual1988 refl1513 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1513))

private theorem pair1514 : RangePair 1514 1515 :=
  onePair 1514 (pair_covered ret_all_complete scope ranks1514 linked (by decide +kernel) 1514 22 (by decide)
    rows1514 rows1987 actual1514 actual1987 refl1514 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1514))

private theorem pair1515 : RangePair 1515 1516 :=
  onePair 1515 (pair_covered ret_all_complete scope ranks1515 linked (by decide +kernel) 1515 22 (by decide)
    rows1515 rows1986 actual1515 actual1986 refl1515 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1515))

private theorem pair1516 : RangePair 1516 1517 :=
  onePair 1516 (pair_covered ret_all_complete scope ranks1516 linked (by decide +kernel) 1516 22 (by decide)
    rows1516 rows1985 actual1516 actual1985 refl1516 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1516))

theorem complete : RangePair 1498 1517 := 
  (joinPair (joinPair (joinPair (joinPair pair1498 pair1499) (joinPair pair1500 pair1501)) (joinPair (joinPair pair1502 pair1503) (joinPair pair1504 (joinPair pair1505 pair1506)))) (joinPair (joinPair (joinPair pair1507 pair1508) (joinPair pair1509 (joinPair pair1510 pair1511))) (joinPair (joinPair pair1512 pair1513) (joinPair pair1514 (joinPair pair1515 pair1516)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1498_1517
