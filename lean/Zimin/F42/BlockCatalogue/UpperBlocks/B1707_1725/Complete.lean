import Zimin.F42.BlockCatalogue.UpperBlocks.B1707_1725.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1707_1725
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk27136 {r : LabelGraph.Row} (h : r ∈ r027136) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk27264 {r : LabelGraph.Row} (h : r ∈ r027264) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk27392 {r : LabelGraph.Row} (h : r ∈ r027392) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk28288 {r : LabelGraph.Row} (h : r ∈ r028288) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk28416 {r : LabelGraph.Row} (h : r ∈ r028416) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk28544 {r : LabelGraph.Row} (h : r ∈ r028544) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem src1707 : rows1707 = (r027136.drop 79).take 16 := by decide +kernel
theorem actual1707 (r : LabelGraph.Row) (hr : r ∈ rows1707) : r ∈ blockRows := by
  rw [src1707] at hr
  exact chunk27136 (mem_slice rfl hr)

private theorem src1708 : rows1708 = (r027136.drop 95).take 23 := by decide +kernel
theorem actual1708 (r : LabelGraph.Row) (hr : r ∈ rows1708) : r ∈ blockRows := by
  rw [src1708] at hr
  exact chunk27136 (mem_slice rfl hr)

private theorem src1709 : rows1709 = (r027136.drop 118).take 10 ++ (r027264.drop 0).take 3 := by decide +kernel
theorem actual1709 (r : LabelGraph.Row) (hr : r ∈ rows1709) : r ∈ blockRows := by
  rw [src1709] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk27136 (mem_slice rfl h)) (fun h => chunk27264 (mem_slice rfl h))

private theorem src1710 : rows1710 = (r027264.drop 3).take 16 := by decide +kernel
theorem actual1710 (r : LabelGraph.Row) (hr : r ∈ rows1710) : r ∈ blockRows := by
  rw [src1710] at hr
  exact chunk27264 (mem_slice rfl hr)

private theorem src1711 : rows1711 = (r027264.drop 19).take 23 := by decide +kernel
theorem actual1711 (r : LabelGraph.Row) (hr : r ∈ rows1711) : r ∈ blockRows := by
  rw [src1711] at hr
  exact chunk27264 (mem_slice rfl hr)

private theorem src1712 : rows1712 = (r027264.drop 42).take 13 := by decide +kernel
theorem actual1712 (r : LabelGraph.Row) (hr : r ∈ rows1712) : r ∈ blockRows := by
  rw [src1712] at hr
  exact chunk27264 (mem_slice rfl hr)

private theorem src1713 : rows1713 = (r027264.drop 55).take 16 := by decide +kernel
theorem actual1713 (r : LabelGraph.Row) (hr : r ∈ rows1713) : r ∈ blockRows := by
  rw [src1713] at hr
  exact chunk27264 (mem_slice rfl hr)

private theorem src1714 : rows1714 = (r027264.drop 71).take 23 := by decide +kernel
theorem actual1714 (r : LabelGraph.Row) (hr : r ∈ rows1714) : r ∈ blockRows := by
  rw [src1714] at hr
  exact chunk27264 (mem_slice rfl hr)

private theorem src1715 : rows1715 = (r027264.drop 94).take 13 := by decide +kernel
theorem actual1715 (r : LabelGraph.Row) (hr : r ∈ rows1715) : r ∈ blockRows := by
  rw [src1715] at hr
  exact chunk27264 (mem_slice rfl hr)

private theorem src1716 : rows1716 = (r027264.drop 107).take 16 := by decide +kernel
theorem actual1716 (r : LabelGraph.Row) (hr : r ∈ rows1716) : r ∈ blockRows := by
  rw [src1716] at hr
  exact chunk27264 (mem_slice rfl hr)

private theorem src1717 : rows1717 = (r027264.drop 123).take 5 ++ (r027392.drop 0).take 18 := by decide +kernel
theorem actual1717 (r : LabelGraph.Row) (hr : r ∈ rows1717) : r ∈ blockRows := by
  rw [src1717] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk27264 (mem_slice rfl h)) (fun h => chunk27392 (mem_slice rfl h))

private theorem src1718 : rows1718 = (r027392.drop 18).take 13 := by decide +kernel
theorem actual1718 (r : LabelGraph.Row) (hr : r ∈ rows1718) : r ∈ blockRows := by
  rw [src1718] at hr
  exact chunk27392 (mem_slice rfl hr)

private theorem src1719 : rows1719 = (r027392.drop 31).take 14 := by decide +kernel
theorem actual1719 (r : LabelGraph.Row) (hr : r ∈ rows1719) : r ∈ blockRows := by
  rw [src1719] at hr
  exact chunk27392 (mem_slice rfl hr)

private theorem src1720 : rows1720 = (r027392.drop 45).take 14 := by decide +kernel
theorem actual1720 (r : LabelGraph.Row) (hr : r ∈ rows1720) : r ∈ blockRows := by
  rw [src1720] at hr
  exact chunk27392 (mem_slice rfl hr)

private theorem src1721 : rows1721 = (r027392.drop 59).take 14 := by decide +kernel
theorem actual1721 (r : LabelGraph.Row) (hr : r ∈ rows1721) : r ∈ blockRows := by
  rw [src1721] at hr
  exact chunk27392 (mem_slice rfl hr)

private theorem src1722 : rows1722 = (r027392.drop 73).take 14 := by decide +kernel
theorem actual1722 (r : LabelGraph.Row) (hr : r ∈ rows1722) : r ∈ blockRows := by
  rw [src1722] at hr
  exact chunk27392 (mem_slice rfl hr)

private theorem src1723 : rows1723 = (r027392.drop 87).take 14 := by decide +kernel
theorem actual1723 (r : LabelGraph.Row) (hr : r ∈ rows1723) : r ∈ blockRows := by
  rw [src1723] at hr
  exact chunk27392 (mem_slice rfl hr)

private theorem src1724 : rows1724 = (r027392.drop 101).take 14 := by decide +kernel
theorem actual1724 (r : LabelGraph.Row) (hr : r ∈ rows1724) : r ∈ blockRows := by
  rw [src1724] at hr
  exact chunk27392 (mem_slice rfl hr)

private theorem src1777 : rows1777 = (r028288.drop 19).take 14 := by decide +kernel
theorem actual1777 (r : LabelGraph.Row) (hr : r ∈ rows1777) : r ∈ blockRows := by
  rw [src1777] at hr
  exact chunk28288 (mem_slice rfl hr)

private theorem src1778 : rows1778 = (r028288.drop 33).take 14 := by decide +kernel
theorem actual1778 (r : LabelGraph.Row) (hr : r ∈ rows1778) : r ∈ blockRows := by
  rw [src1778] at hr
  exact chunk28288 (mem_slice rfl hr)

private theorem src1779 : rows1779 = (r028288.drop 47).take 14 := by decide +kernel
theorem actual1779 (r : LabelGraph.Row) (hr : r ∈ rows1779) : r ∈ blockRows := by
  rw [src1779] at hr
  exact chunk28288 (mem_slice rfl hr)

private theorem src1780 : rows1780 = (r028288.drop 61).take 14 := by decide +kernel
theorem actual1780 (r : LabelGraph.Row) (hr : r ∈ rows1780) : r ∈ blockRows := by
  rw [src1780] at hr
  exact chunk28288 (mem_slice rfl hr)

private theorem src1781 : rows1781 = (r028288.drop 75).take 14 := by decide +kernel
theorem actual1781 (r : LabelGraph.Row) (hr : r ∈ rows1781) : r ∈ blockRows := by
  rw [src1781] at hr
  exact chunk28288 (mem_slice rfl hr)

private theorem src1782 : rows1782 = (r028288.drop 89).take 14 := by decide +kernel
theorem actual1782 (r : LabelGraph.Row) (hr : r ∈ rows1782) : r ∈ blockRows := by
  rw [src1782] at hr
  exact chunk28288 (mem_slice rfl hr)

private theorem src1783 : rows1783 = (r028288.drop 103).take 13 := by decide +kernel
theorem actual1783 (r : LabelGraph.Row) (hr : r ∈ rows1783) : r ∈ blockRows := by
  rw [src1783] at hr
  exact chunk28288 (mem_slice rfl hr)

private theorem src1784 : rows1784 = (r028288.drop 116).take 12 ++ (r028416.drop 0).take 11 := by decide +kernel
theorem actual1784 (r : LabelGraph.Row) (hr : r ∈ rows1784) : r ∈ blockRows := by
  rw [src1784] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk28288 (mem_slice rfl h)) (fun h => chunk28416 (mem_slice rfl h))

private theorem src1785 : rows1785 = (r028416.drop 11).take 16 := by decide +kernel
theorem actual1785 (r : LabelGraph.Row) (hr : r ∈ rows1785) : r ∈ blockRows := by
  rw [src1785] at hr
  exact chunk28416 (mem_slice rfl hr)

private theorem src1786 : rows1786 = (r028416.drop 27).take 13 := by decide +kernel
theorem actual1786 (r : LabelGraph.Row) (hr : r ∈ rows1786) : r ∈ blockRows := by
  rw [src1786] at hr
  exact chunk28416 (mem_slice rfl hr)

private theorem src1787 : rows1787 = (r028416.drop 40).take 23 := by decide +kernel
theorem actual1787 (r : LabelGraph.Row) (hr : r ∈ rows1787) : r ∈ blockRows := by
  rw [src1787] at hr
  exact chunk28416 (mem_slice rfl hr)

private theorem src1788 : rows1788 = (r028416.drop 63).take 16 := by decide +kernel
theorem actual1788 (r : LabelGraph.Row) (hr : r ∈ rows1788) : r ∈ blockRows := by
  rw [src1788] at hr
  exact chunk28416 (mem_slice rfl hr)

private theorem src1789 : rows1789 = (r028416.drop 79).take 13 := by decide +kernel
theorem actual1789 (r : LabelGraph.Row) (hr : r ∈ rows1789) : r ∈ blockRows := by
  rw [src1789] at hr
  exact chunk28416 (mem_slice rfl hr)

private theorem src1790 : rows1790 = (r028416.drop 92).take 23 := by decide +kernel
theorem actual1790 (r : LabelGraph.Row) (hr : r ∈ rows1790) : r ∈ blockRows := by
  rw [src1790] at hr
  exact chunk28416 (mem_slice rfl hr)

private theorem src1791 : rows1791 = (r028416.drop 115).take 13 ++ (r028544.drop 0).take 3 := by decide +kernel
theorem actual1791 (r : LabelGraph.Row) (hr : r ∈ rows1791) : r ∈ blockRows := by
  rw [src1791] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk28416 (mem_slice rfl h)) (fun h => chunk28544 (mem_slice rfl h))

private theorem src1792 : rows1792 = (r028544.drop 3).take 13 := by decide +kernel
theorem actual1792 (r : LabelGraph.Row) (hr : r ∈ rows1792) : r ∈ blockRows := by
  rw [src1792] at hr
  exact chunk28544 (mem_slice rfl hr)

private theorem src1793 : rows1793 = (r028544.drop 16).take 23 := by decide +kernel
theorem actual1793 (r : LabelGraph.Row) (hr : r ∈ rows1793) : r ∈ blockRows := by
  rw [src1793] at hr
  exact chunk28544 (mem_slice rfl hr)

private theorem src1794 : rows1794 = (r028544.drop 39).take 16 := by decide +kernel
theorem actual1794 (r : LabelGraph.Row) (hr : r ∈ rows1794) : r ∈ blockRows := by
  rw [src1794] at hr
  exact chunk28544 (mem_slice rfl hr)

theorem refl1707 : ∀ r ∈ rows1707, ∃ q ∈ rows1794, MirrorRow r q :=
  reflectRow_reached rows1707 rows1794 (by decide +kernel)

theorem refl1708 : ∀ r ∈ rows1708, ∃ q ∈ rows1793, MirrorRow r q :=
  reflectRow_reached rows1708 rows1793 (by decide +kernel)

theorem refl1709 : ∀ r ∈ rows1709, ∃ q ∈ rows1792, MirrorRow r q :=
  reflectRow_reached rows1709 rows1792 (by decide +kernel)

theorem refl1710 : ∀ r ∈ rows1710, ∃ q ∈ rows1791, MirrorRow r q :=
  reflectRow_reached rows1710 rows1791 (by decide +kernel)

theorem refl1711 : ∀ r ∈ rows1711, ∃ q ∈ rows1790, MirrorRow r q :=
  reflectRow_reached rows1711 rows1790 (by decide +kernel)

theorem refl1712 : ∀ r ∈ rows1712, ∃ q ∈ rows1789, MirrorRow r q :=
  reflectRow_reached rows1712 rows1789 (by decide +kernel)

theorem refl1713 : ∀ r ∈ rows1713, ∃ q ∈ rows1788, MirrorRow r q :=
  reflectRow_reached rows1713 rows1788 (by decide +kernel)

theorem refl1714 : ∀ r ∈ rows1714, ∃ q ∈ rows1787, MirrorRow r q :=
  reflectRow_reached rows1714 rows1787 (by decide +kernel)

theorem refl1715 : ∀ r ∈ rows1715, ∃ q ∈ rows1786, MirrorRow r q :=
  reflectRow_reached rows1715 rows1786 (by decide +kernel)

theorem refl1716 : ∀ r ∈ rows1716, ∃ q ∈ rows1785, MirrorRow r q :=
  reflectRow_reached rows1716 rows1785 (by decide +kernel)

theorem refl1717 : ∀ r ∈ rows1717, ∃ q ∈ rows1784, MirrorRow r q :=
  reflectRow_reached rows1717 rows1784 (by decide +kernel)

theorem refl1718 : ∀ r ∈ rows1718, ∃ q ∈ rows1783, MirrorRow r q :=
  reflectRow_reached rows1718 rows1783 (by decide +kernel)

theorem refl1719 : ∀ r ∈ rows1719, ∃ q ∈ rows1782, MirrorRow r q :=
  reflectRow_reached rows1719 rows1782 (by decide +kernel)

theorem refl1720 : ∀ r ∈ rows1720, ∃ q ∈ rows1781, MirrorRow r q :=
  reflectRow_reached rows1720 rows1781 (by decide +kernel)

theorem refl1721 : ∀ r ∈ rows1721, ∃ q ∈ rows1780, MirrorRow r q :=
  reflectRow_reached rows1721 rows1780 (by decide +kernel)

theorem refl1722 : ∀ r ∈ rows1722, ∃ q ∈ rows1779, MirrorRow r q :=
  reflectRow_reached rows1722 rows1779 (by decide +kernel)

theorem refl1723 : ∀ r ∈ rows1723, ∃ q ∈ rows1778, MirrorRow r q :=
  reflectRow_reached rows1723 rows1778 (by decide +kernel)

theorem refl1724 : ∀ r ∈ rows1724, ∃ q ∈ rows1777, MirrorRow r q :=
  reflectRow_reached rows1724 rows1777 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1707 : RangePair 1707 1708 :=
  onePair 1707 (pair_covered ret_all_complete scope ranks1707 linked (by decide +kernel) 1707 22 (by decide)
    rows1707 rows1794 actual1707 actual1794 refl1707 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1707))

private theorem pair1708 : RangePair 1708 1709 :=
  onePair 1708 (pair_covered ret_all_complete scope ranks1708 linked (by decide +kernel) 1708 22 (by decide)
    rows1708 rows1793 actual1708 actual1793 refl1708 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1708))

private theorem pair1709 : RangePair 1709 1710 :=
  onePair 1709 (pair_covered ret_all_complete scope ranks1709 linked (by decide +kernel) 1709 22 (by decide)
    rows1709 rows1792 actual1709 actual1792 refl1709 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1709))

private theorem pair1710 : RangePair 1710 1711 :=
  onePair 1710 (pair_covered ret_all_complete scope ranks1710 linked (by decide +kernel) 1710 22 (by decide)
    rows1710 rows1791 actual1710 actual1791 refl1710 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1710))

private theorem pair1711 : RangePair 1711 1712 :=
  onePair 1711 (pair_covered ret_all_complete scope ranks1711 linked (by decide +kernel) 1711 22 (by decide)
    rows1711 rows1790 actual1711 actual1790 refl1711 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1711))

private theorem pair1712 : RangePair 1712 1713 :=
  onePair 1712 (pair_covered ret_all_complete scope ranks1712 linked (by decide +kernel) 1712 22 (by decide)
    rows1712 rows1789 actual1712 actual1789 refl1712 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1712))

private theorem pair1713 : RangePair 1713 1714 :=
  onePair 1713 (pair_covered ret_all_complete scope ranks1713 linked (by decide +kernel) 1713 22 (by decide)
    rows1713 rows1788 actual1713 actual1788 refl1713 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1713))

private theorem pair1714 : RangePair 1714 1715 :=
  onePair 1714 (pair_covered ret_all_complete scope ranks1714 linked (by decide +kernel) 1714 22 (by decide)
    rows1714 rows1787 actual1714 actual1787 refl1714 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1714))

private theorem pair1715 : RangePair 1715 1716 :=
  onePair 1715 (pair_covered ret_all_complete scope ranks1715 linked (by decide +kernel) 1715 22 (by decide)
    rows1715 rows1786 actual1715 actual1786 refl1715 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1715))

private theorem pair1716 : RangePair 1716 1717 :=
  onePair 1716 (pair_covered ret_all_complete scope ranks1716 linked (by decide +kernel) 1716 22 (by decide)
    rows1716 rows1785 actual1716 actual1785 refl1716 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1716))

private theorem pair1717 : RangePair 1717 1718 :=
  onePair 1717 (pair_covered ret_all_complete scope ranks1717 linked (by decide +kernel) 1717 22 (by decide)
    rows1717 rows1784 actual1717 actual1784 refl1717 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1717))

private theorem pair1718 : RangePair 1718 1719 :=
  onePair 1718 (pair_covered ret_all_complete scope ranks1718 linked (by decide +kernel) 1718 22 (by decide)
    rows1718 rows1783 actual1718 actual1783 refl1718 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1718))

private theorem pair1719 : RangePair 1719 1720 :=
  onePair 1719 (pair_covered ret_all_complete scope ranks1719 linked (by decide +kernel) 1719 22 (by decide)
    rows1719 rows1782 actual1719 actual1782 refl1719 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1719))

private theorem pair1720 : RangePair 1720 1721 :=
  onePair 1720 (pair_covered ret_all_complete scope ranks1720 linked (by decide +kernel) 1720 22 (by decide)
    rows1720 rows1781 actual1720 actual1781 refl1720 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1720))

private theorem pair1721 : RangePair 1721 1722 :=
  onePair 1721 (pair_covered ret_all_complete scope ranks1721 linked (by decide +kernel) 1721 22 (by decide)
    rows1721 rows1780 actual1721 actual1780 refl1721 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1721))

private theorem pair1722 : RangePair 1722 1723 :=
  onePair 1722 (pair_covered ret_all_complete scope ranks1722 linked (by decide +kernel) 1722 22 (by decide)
    rows1722 rows1779 actual1722 actual1779 refl1722 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1722))

private theorem pair1723 : RangePair 1723 1724 :=
  onePair 1723 (pair_covered ret_all_complete scope ranks1723 linked (by decide +kernel) 1723 22 (by decide)
    rows1723 rows1778 actual1723 actual1778 refl1723 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1723))

private theorem pair1724 : RangePair 1724 1725 :=
  onePair 1724 (pair_covered ret_all_complete scope ranks1724 linked (by decide +kernel) 1724 22 (by decide)
    rows1724 rows1777 actual1724 actual1777 refl1724 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1724))

theorem complete : RangePair 1707 1725 := 
  (joinPair (joinPair (joinPair (joinPair pair1707 pair1708) (joinPair pair1709 pair1710)) (joinPair (joinPair pair1711 pair1712) (joinPair pair1713 (joinPair pair1714 pair1715)))) (joinPair (joinPair (joinPair pair1716 pair1717) (joinPair pair1718 pair1719)) (joinPair (joinPair pair1720 pair1721) (joinPair pair1722 (joinPair pair1723 pair1724)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1707_1725
