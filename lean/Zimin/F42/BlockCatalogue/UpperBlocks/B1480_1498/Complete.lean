import Zimin.F42.BlockCatalogue.UpperBlocks.B1480_1498.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1480_1498
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk23808 {r : LabelGraph.Row} (h : r ∈ r023808) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk23936 {r : LabelGraph.Row} (h : r ∈ r023936) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk24064 {r : LabelGraph.Row} (h : r ∈ r024064) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk24192 {r : LabelGraph.Row} (h : r ∈ r024192) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk31488 {r : LabelGraph.Row} (h : r ∈ r031488) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk31616 {r : LabelGraph.Row} (h : r ∈ r031616) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk31744 {r : LabelGraph.Row} (h : r ∈ r031744) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk31872 {r : LabelGraph.Row} (h : r ∈ r031872) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1480 : rows1480 = (r023808.drop 112).take 16 ++ (r023936.drop 0).take 7 := by decide +kernel
theorem actual1480 (r : LabelGraph.Row) (hr : r ∈ rows1480) : r ∈ blockRows := by
  rw [src1480] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk23808 (mem_slice rfl h)) (fun h => chunk23936 (mem_slice rfl h))

private theorem src1481 : rows1481 = (r023936.drop 7).take 13 := by decide +kernel
theorem actual1481 (r : LabelGraph.Row) (hr : r ∈ rows1481) : r ∈ blockRows := by
  rw [src1481] at hr
  exact chunk23936 (mem_slice rfl hr)

private theorem src1482 : rows1482 = (r023936.drop 20).take 16 := by decide +kernel
theorem actual1482 (r : LabelGraph.Row) (hr : r ∈ rows1482) : r ∈ blockRows := by
  rw [src1482] at hr
  exact chunk23936 (mem_slice rfl hr)

private theorem src1483 : rows1483 = (r023936.drop 36).take 23 := by decide +kernel
theorem actual1483 (r : LabelGraph.Row) (hr : r ∈ rows1483) : r ∈ blockRows := by
  rw [src1483] at hr
  exact chunk23936 (mem_slice rfl hr)

private theorem src1484 : rows1484 = (r023936.drop 59).take 13 := by decide +kernel
theorem actual1484 (r : LabelGraph.Row) (hr : r ∈ rows1484) : r ∈ blockRows := by
  rw [src1484] at hr
  exact chunk23936 (mem_slice rfl hr)

private theorem src1485 : rows1485 = (r023936.drop 72).take 16 := by decide +kernel
theorem actual1485 (r : LabelGraph.Row) (hr : r ∈ rows1485) : r ∈ blockRows := by
  rw [src1485] at hr
  exact chunk23936 (mem_slice rfl hr)

private theorem src1486 : rows1486 = (r023936.drop 88).take 23 := by decide +kernel
theorem actual1486 (r : LabelGraph.Row) (hr : r ∈ rows1486) : r ∈ blockRows := by
  rw [src1486] at hr
  exact chunk23936 (mem_slice rfl hr)

private theorem src1487 : rows1487 = (r023936.drop 111).take 13 := by decide +kernel
theorem actual1487 (r : LabelGraph.Row) (hr : r ∈ rows1487) : r ∈ blockRows := by
  rw [src1487] at hr
  exact chunk23936 (mem_slice rfl hr)

private theorem src1488 : rows1488 = (r023936.drop 124).take 4 ++ (r024064.drop 0).take 12 := by decide +kernel
theorem actual1488 (r : LabelGraph.Row) (hr : r ∈ rows1488) : r ∈ blockRows := by
  rw [src1488] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk23936 (mem_slice rfl h)) (fun h => chunk24064 (mem_slice rfl h))

private theorem src1489 : rows1489 = (r024064.drop 12).take 23 := by decide +kernel
theorem actual1489 (r : LabelGraph.Row) (hr : r ∈ rows1489) : r ∈ blockRows := by
  rw [src1489] at hr
  exact chunk24064 (mem_slice rfl hr)

private theorem src1490 : rows1490 = (r024064.drop 35).take 13 := by decide +kernel
theorem actual1490 (r : LabelGraph.Row) (hr : r ∈ rows1490) : r ∈ blockRows := by
  rw [src1490] at hr
  exact chunk24064 (mem_slice rfl hr)

private theorem src1491 : rows1491 = (r024064.drop 48).take 14 := by decide +kernel
theorem actual1491 (r : LabelGraph.Row) (hr : r ∈ rows1491) : r ∈ blockRows := by
  rw [src1491] at hr
  exact chunk24064 (mem_slice rfl hr)

private theorem src1492 : rows1492 = (r024064.drop 62).take 14 := by decide +kernel
theorem actual1492 (r : LabelGraph.Row) (hr : r ∈ rows1492) : r ∈ blockRows := by
  rw [src1492] at hr
  exact chunk24064 (mem_slice rfl hr)

private theorem src1493 : rows1493 = (r024064.drop 76).take 14 := by decide +kernel
theorem actual1493 (r : LabelGraph.Row) (hr : r ∈ rows1493) : r ∈ blockRows := by
  rw [src1493] at hr
  exact chunk24064 (mem_slice rfl hr)

private theorem src1494 : rows1494 = (r024064.drop 90).take 14 := by decide +kernel
theorem actual1494 (r : LabelGraph.Row) (hr : r ∈ rows1494) : r ∈ blockRows := by
  rw [src1494] at hr
  exact chunk24064 (mem_slice rfl hr)

private theorem src1495 : rows1495 = (r024064.drop 104).take 14 := by decide +kernel
theorem actual1495 (r : LabelGraph.Row) (hr : r ∈ rows1495) : r ∈ blockRows := by
  rw [src1495] at hr
  exact chunk24064 (mem_slice rfl hr)

private theorem src1496 : rows1496 = (r024064.drop 118).take 10 ++ (r024192.drop 0).take 4 := by decide +kernel
theorem actual1496 (r : LabelGraph.Row) (hr : r ∈ rows1496) : r ∈ blockRows := by
  rw [src1496] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk24064 (mem_slice rfl h)) (fun h => chunk24192 (mem_slice rfl h))

private theorem src1497 : rows1497 = (r024192.drop 4).take 14 := by decide +kernel
theorem actual1497 (r : LabelGraph.Row) (hr : r ∈ rows1497) : r ∈ blockRows := by
  rw [src1497] at hr
  exact chunk24192 (mem_slice rfl hr)

private theorem src2004 : rows2004 = (r031488.drop 116).take 12 ++ (r031616.drop 0).take 2 := by decide +kernel
theorem actual2004 (r : LabelGraph.Row) (hr : r ∈ rows2004) : r ∈ blockRows := by
  rw [src2004] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk31488 (mem_slice rfl h)) (fun h => chunk31616 (mem_slice rfl h))

private theorem src2005 : rows2005 = (r031616.drop 2).take 14 := by decide +kernel
theorem actual2005 (r : LabelGraph.Row) (hr : r ∈ rows2005) : r ∈ blockRows := by
  rw [src2005] at hr
  exact chunk31616 (mem_slice rfl hr)

private theorem src2006 : rows2006 = (r031616.drop 16).take 14 := by decide +kernel
theorem actual2006 (r : LabelGraph.Row) (hr : r ∈ rows2006) : r ∈ blockRows := by
  rw [src2006] at hr
  exact chunk31616 (mem_slice rfl hr)

private theorem src2007 : rows2007 = (r031616.drop 30).take 14 := by decide +kernel
theorem actual2007 (r : LabelGraph.Row) (hr : r ∈ rows2007) : r ∈ blockRows := by
  rw [src2007] at hr
  exact chunk31616 (mem_slice rfl hr)

private theorem src2008 : rows2008 = (r031616.drop 44).take 14 := by decide +kernel
theorem actual2008 (r : LabelGraph.Row) (hr : r ∈ rows2008) : r ∈ blockRows := by
  rw [src2008] at hr
  exact chunk31616 (mem_slice rfl hr)

private theorem src2009 : rows2009 = (r031616.drop 58).take 14 := by decide +kernel
theorem actual2009 (r : LabelGraph.Row) (hr : r ∈ rows2009) : r ∈ blockRows := by
  rw [src2009] at hr
  exact chunk31616 (mem_slice rfl hr)

private theorem src2010 : rows2010 = (r031616.drop 72).take 14 := by decide +kernel
theorem actual2010 (r : LabelGraph.Row) (hr : r ∈ rows2010) : r ∈ blockRows := by
  rw [src2010] at hr
  exact chunk31616 (mem_slice rfl hr)

private theorem src2011 : rows2011 = (r031616.drop 86).take 13 := by decide +kernel
theorem actual2011 (r : LabelGraph.Row) (hr : r ∈ rows2011) : r ∈ blockRows := by
  rw [src2011] at hr
  exact chunk31616 (mem_slice rfl hr)

private theorem src2012 : rows2012 = (r031616.drop 99).take 23 := by decide +kernel
theorem actual2012 (r : LabelGraph.Row) (hr : r ∈ rows2012) : r ∈ blockRows := by
  rw [src2012] at hr
  exact chunk31616 (mem_slice rfl hr)

private theorem src2013 : rows2013 = (r031616.drop 122).take 6 ++ (r031744.drop 0).take 10 := by decide +kernel
theorem actual2013 (r : LabelGraph.Row) (hr : r ∈ rows2013) : r ∈ blockRows := by
  rw [src2013] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk31616 (mem_slice rfl h)) (fun h => chunk31744 (mem_slice rfl h))

private theorem src2014 : rows2014 = (r031744.drop 10).take 13 := by decide +kernel
theorem actual2014 (r : LabelGraph.Row) (hr : r ∈ rows2014) : r ∈ blockRows := by
  rw [src2014] at hr
  exact chunk31744 (mem_slice rfl hr)

private theorem src2015 : rows2015 = (r031744.drop 23).take 23 := by decide +kernel
theorem actual2015 (r : LabelGraph.Row) (hr : r ∈ rows2015) : r ∈ blockRows := by
  rw [src2015] at hr
  exact chunk31744 (mem_slice rfl hr)

private theorem src2016 : rows2016 = (r031744.drop 46).take 16 := by decide +kernel
theorem actual2016 (r : LabelGraph.Row) (hr : r ∈ rows2016) : r ∈ blockRows := by
  rw [src2016] at hr
  exact chunk31744 (mem_slice rfl hr)

private theorem src2017 : rows2017 = (r031744.drop 62).take 13 := by decide +kernel
theorem actual2017 (r : LabelGraph.Row) (hr : r ∈ rows2017) : r ∈ blockRows := by
  rw [src2017] at hr
  exact chunk31744 (mem_slice rfl hr)

private theorem src2018 : rows2018 = (r031744.drop 75).take 23 := by decide +kernel
theorem actual2018 (r : LabelGraph.Row) (hr : r ∈ rows2018) : r ∈ blockRows := by
  rw [src2018] at hr
  exact chunk31744 (mem_slice rfl hr)

private theorem src2019 : rows2019 = (r031744.drop 98).take 16 := by decide +kernel
theorem actual2019 (r : LabelGraph.Row) (hr : r ∈ rows2019) : r ∈ blockRows := by
  rw [src2019] at hr
  exact chunk31744 (mem_slice rfl hr)

private theorem src2020 : rows2020 = (r031744.drop 114).take 13 := by decide +kernel
theorem actual2020 (r : LabelGraph.Row) (hr : r ∈ rows2020) : r ∈ blockRows := by
  rw [src2020] at hr
  exact chunk31744 (mem_slice rfl hr)

private theorem src2021 : rows2021 = (r031744.drop 127).take 1 ++ (r031872.drop 0).take 22 := by decide +kernel
theorem actual2021 (r : LabelGraph.Row) (hr : r ∈ rows2021) : r ∈ blockRows := by
  rw [src2021] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk31744 (mem_slice rfl h)) (fun h => chunk31872 (mem_slice rfl h))

theorem refl1480 : ∀ r ∈ rows1480, ∃ q ∈ rows2021, MirrorRow r q :=
  reflectRow_reached rows1480 rows2021 (by decide +kernel)

theorem refl1481 : ∀ r ∈ rows1481, ∃ q ∈ rows2020, MirrorRow r q :=
  reflectRow_reached rows1481 rows2020 (by decide +kernel)

theorem refl1482 : ∀ r ∈ rows1482, ∃ q ∈ rows2019, MirrorRow r q :=
  reflectRow_reached rows1482 rows2019 (by decide +kernel)

theorem refl1483 : ∀ r ∈ rows1483, ∃ q ∈ rows2018, MirrorRow r q :=
  reflectRow_reached rows1483 rows2018 (by decide +kernel)

theorem refl1484 : ∀ r ∈ rows1484, ∃ q ∈ rows2017, MirrorRow r q :=
  reflectRow_reached rows1484 rows2017 (by decide +kernel)

theorem refl1485 : ∀ r ∈ rows1485, ∃ q ∈ rows2016, MirrorRow r q :=
  reflectRow_reached rows1485 rows2016 (by decide +kernel)

theorem refl1486 : ∀ r ∈ rows1486, ∃ q ∈ rows2015, MirrorRow r q :=
  reflectRow_reached rows1486 rows2015 (by decide +kernel)

theorem refl1487 : ∀ r ∈ rows1487, ∃ q ∈ rows2014, MirrorRow r q :=
  reflectRow_reached rows1487 rows2014 (by decide +kernel)

theorem refl1488 : ∀ r ∈ rows1488, ∃ q ∈ rows2013, MirrorRow r q :=
  reflectRow_reached rows1488 rows2013 (by decide +kernel)

theorem refl1489 : ∀ r ∈ rows1489, ∃ q ∈ rows2012, MirrorRow r q :=
  reflectRow_reached rows1489 rows2012 (by decide +kernel)

theorem refl1490 : ∀ r ∈ rows1490, ∃ q ∈ rows2011, MirrorRow r q :=
  reflectRow_reached rows1490 rows2011 (by decide +kernel)

theorem refl1491 : ∀ r ∈ rows1491, ∃ q ∈ rows2010, MirrorRow r q :=
  reflectRow_reached rows1491 rows2010 (by decide +kernel)

theorem refl1492 : ∀ r ∈ rows1492, ∃ q ∈ rows2009, MirrorRow r q :=
  reflectRow_reached rows1492 rows2009 (by decide +kernel)

theorem refl1493 : ∀ r ∈ rows1493, ∃ q ∈ rows2008, MirrorRow r q :=
  reflectRow_reached rows1493 rows2008 (by decide +kernel)

theorem refl1494 : ∀ r ∈ rows1494, ∃ q ∈ rows2007, MirrorRow r q :=
  reflectRow_reached rows1494 rows2007 (by decide +kernel)

theorem refl1495 : ∀ r ∈ rows1495, ∃ q ∈ rows2006, MirrorRow r q :=
  reflectRow_reached rows1495 rows2006 (by decide +kernel)

theorem refl1496 : ∀ r ∈ rows1496, ∃ q ∈ rows2005, MirrorRow r q :=
  reflectRow_reached rows1496 rows2005 (by decide +kernel)

theorem refl1497 : ∀ r ∈ rows1497, ∃ q ∈ rows2004, MirrorRow r q :=
  reflectRow_reached rows1497 rows2004 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1480 : RangePair 1480 1481 :=
  onePair 1480 (pair_covered ret_all_complete scope ranks1480 linked (by decide +kernel) 1480 22 (by decide)
    rows1480 rows2021 actual1480 actual2021 refl1480 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1480))

private theorem pair1481 : RangePair 1481 1482 :=
  onePair 1481 (pair_covered ret_all_complete scope ranks1481 linked (by decide +kernel) 1481 22 (by decide)
    rows1481 rows2020 actual1481 actual2020 refl1481 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1481))

private theorem pair1482 : RangePair 1482 1483 :=
  onePair 1482 (pair_covered ret_all_complete scope ranks1482 linked (by decide +kernel) 1482 22 (by decide)
    rows1482 rows2019 actual1482 actual2019 refl1482 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1482))

private theorem pair1483 : RangePair 1483 1484 :=
  onePair 1483 (pair_covered ret_all_complete scope ranks1483 linked (by decide +kernel) 1483 22 (by decide)
    rows1483 rows2018 actual1483 actual2018 refl1483 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1483))

private theorem pair1484 : RangePair 1484 1485 :=
  onePair 1484 (pair_covered ret_all_complete scope ranks1484 linked (by decide +kernel) 1484 22 (by decide)
    rows1484 rows2017 actual1484 actual2017 refl1484 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1484))

private theorem pair1485 : RangePair 1485 1486 :=
  onePair 1485 (pair_covered ret_all_complete scope ranks1485 linked (by decide +kernel) 1485 22 (by decide)
    rows1485 rows2016 actual1485 actual2016 refl1485 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1485))

private theorem pair1486 : RangePair 1486 1487 :=
  onePair 1486 (pair_covered ret_all_complete scope ranks1486 linked (by decide +kernel) 1486 22 (by decide)
    rows1486 rows2015 actual1486 actual2015 refl1486 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1486))

private theorem pair1487 : RangePair 1487 1488 :=
  onePair 1487 (pair_covered ret_all_complete scope ranks1487 linked (by decide +kernel) 1487 22 (by decide)
    rows1487 rows2014 actual1487 actual2014 refl1487 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1487))

private theorem pair1488 : RangePair 1488 1489 :=
  onePair 1488 (pair_covered ret_all_complete scope ranks1488 linked (by decide +kernel) 1488 22 (by decide)
    rows1488 rows2013 actual1488 actual2013 refl1488 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1488))

private theorem pair1489 : RangePair 1489 1490 :=
  onePair 1489 (pair_covered ret_all_complete scope ranks1489 linked (by decide +kernel) 1489 22 (by decide)
    rows1489 rows2012 actual1489 actual2012 refl1489 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1489))

private theorem pair1490 : RangePair 1490 1491 :=
  onePair 1490 (pair_covered ret_all_complete scope ranks1490 linked (by decide +kernel) 1490 22 (by decide)
    rows1490 rows2011 actual1490 actual2011 refl1490 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1490))

private theorem pair1491 : RangePair 1491 1492 :=
  onePair 1491 (pair_covered ret_all_complete scope ranks1491 linked (by decide +kernel) 1491 22 (by decide)
    rows1491 rows2010 actual1491 actual2010 refl1491 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1491))

private theorem pair1492 : RangePair 1492 1493 :=
  onePair 1492 (pair_covered ret_all_complete scope ranks1492 linked (by decide +kernel) 1492 22 (by decide)
    rows1492 rows2009 actual1492 actual2009 refl1492 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1492))

private theorem pair1493 : RangePair 1493 1494 :=
  onePair 1493 (pair_covered ret_all_complete scope ranks1493 linked (by decide +kernel) 1493 22 (by decide)
    rows1493 rows2008 actual1493 actual2008 refl1493 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1493))

private theorem pair1494 : RangePair 1494 1495 :=
  onePair 1494 (pair_covered ret_all_complete scope ranks1494 linked (by decide +kernel) 1494 22 (by decide)
    rows1494 rows2007 actual1494 actual2007 refl1494 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1494))

private theorem pair1495 : RangePair 1495 1496 :=
  onePair 1495 (pair_covered ret_all_complete scope ranks1495 linked (by decide +kernel) 1495 22 (by decide)
    rows1495 rows2006 actual1495 actual2006 refl1495 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1495))

private theorem pair1496 : RangePair 1496 1497 :=
  onePair 1496 (pair_covered ret_all_complete scope ranks1496 linked (by decide +kernel) 1496 22 (by decide)
    rows1496 rows2005 actual1496 actual2005 refl1496 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1496))

private theorem pair1497 : RangePair 1497 1498 :=
  onePair 1497 (pair_covered ret_all_complete scope ranks1497 linked (by decide +kernel) 1497 22 (by decide)
    rows1497 rows2004 actual1497 actual2004 refl1497 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1497))

theorem complete : RangePair 1480 1498 := 
  (joinPair (joinPair (joinPair (joinPair pair1480 pair1481) (joinPair pair1482 pair1483)) (joinPair (joinPair pair1484 pair1485) (joinPair pair1486 (joinPair pair1487 pair1488)))) (joinPair (joinPair (joinPair pair1489 pair1490) (joinPair pair1491 pair1492)) (joinPair (joinPair pair1493 pair1494) (joinPair pair1495 (joinPair pair1496 pair1497)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1480_1498
