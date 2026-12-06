import Zimin.F42.BlockCatalogue.UpperBlocks.B1636_1668.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1636_1668
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk26240 {r : LabelGraph.Row} (h : r ∈ r026240) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk26368 {r : LabelGraph.Row} (h : r ∈ r026368) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk26496 {r : LabelGraph.Row} (h : r ∈ r026496) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk29184 {r : LabelGraph.Row} (h : r ∈ r029184) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk29312 {r : LabelGraph.Row} (h : r ∈ r029312) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk29440 {r : LabelGraph.Row} (h : r ∈ r029440) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1636 : rows1636 = (r026240.drop 9).take 9 := by decide +kernel
theorem actual1636 (r : LabelGraph.Row) (hr : r ∈ rows1636) : r ∈ blockRows := by
  rw [src1636] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1637 : rows1637 = (r026240.drop 18).take 9 := by decide +kernel
theorem actual1637 (r : LabelGraph.Row) (hr : r ∈ rows1637) : r ∈ blockRows := by
  rw [src1637] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1638 : rows1638 = (r026240.drop 27).take 9 := by decide +kernel
theorem actual1638 (r : LabelGraph.Row) (hr : r ∈ rows1638) : r ∈ blockRows := by
  rw [src1638] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1639 : rows1639 = (r026240.drop 36).take 9 := by decide +kernel
theorem actual1639 (r : LabelGraph.Row) (hr : r ∈ rows1639) : r ∈ blockRows := by
  rw [src1639] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1640 : rows1640 = (r026240.drop 45).take 12 := by decide +kernel
theorem actual1640 (r : LabelGraph.Row) (hr : r ∈ rows1640) : r ∈ blockRows := by
  rw [src1640] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1641 : rows1641 = (r026240.drop 57).take 10 := by decide +kernel
theorem actual1641 (r : LabelGraph.Row) (hr : r ∈ rows1641) : r ∈ blockRows := by
  rw [src1641] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1642 : rows1642 = (r026240.drop 67).take 10 := by decide +kernel
theorem actual1642 (r : LabelGraph.Row) (hr : r ∈ rows1642) : r ∈ blockRows := by
  rw [src1642] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1643 : rows1643 = (r026240.drop 77).take 10 := by decide +kernel
theorem actual1643 (r : LabelGraph.Row) (hr : r ∈ rows1643) : r ∈ blockRows := by
  rw [src1643] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1644 : rows1644 = (r026240.drop 87).take 10 := by decide +kernel
theorem actual1644 (r : LabelGraph.Row) (hr : r ∈ rows1644) : r ∈ blockRows := by
  rw [src1644] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1645 : rows1645 = (r026240.drop 97).take 11 := by decide +kernel
theorem actual1645 (r : LabelGraph.Row) (hr : r ∈ rows1645) : r ∈ blockRows := by
  rw [src1645] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1646 : rows1646 = (r026240.drop 108).take 10 := by decide +kernel
theorem actual1646 (r : LabelGraph.Row) (hr : r ∈ rows1646) : r ∈ blockRows := by
  rw [src1646] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1647 : rows1647 = (r026240.drop 118).take 10 := by decide +kernel
theorem actual1647 (r : LabelGraph.Row) (hr : r ∈ rows1647) : r ∈ blockRows := by
  rw [src1647] at hr
  exact chunk26240 (mem_slice rfl hr)

private theorem src1648 : rows1648 = (r026368.drop 0).take 10 := by decide +kernel
theorem actual1648 (r : LabelGraph.Row) (hr : r ∈ rows1648) : r ∈ blockRows := by
  rw [src1648] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1649 : rows1649 = (r026368.drop 10).take 10 := by decide +kernel
theorem actual1649 (r : LabelGraph.Row) (hr : r ∈ rows1649) : r ∈ blockRows := by
  rw [src1649] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1650 : rows1650 = (r026368.drop 20).take 11 := by decide +kernel
theorem actual1650 (r : LabelGraph.Row) (hr : r ∈ rows1650) : r ∈ blockRows := by
  rw [src1650] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1651 : rows1651 = (r026368.drop 31).take 10 := by decide +kernel
theorem actual1651 (r : LabelGraph.Row) (hr : r ∈ rows1651) : r ∈ blockRows := by
  rw [src1651] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1652 : rows1652 = (r026368.drop 41).take 10 := by decide +kernel
theorem actual1652 (r : LabelGraph.Row) (hr : r ∈ rows1652) : r ∈ blockRows := by
  rw [src1652] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1653 : rows1653 = (r026368.drop 51).take 10 := by decide +kernel
theorem actual1653 (r : LabelGraph.Row) (hr : r ∈ rows1653) : r ∈ blockRows := by
  rw [src1653] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1654 : rows1654 = (r026368.drop 61).take 10 := by decide +kernel
theorem actual1654 (r : LabelGraph.Row) (hr : r ∈ rows1654) : r ∈ blockRows := by
  rw [src1654] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1655 : rows1655 = (r026368.drop 71).take 11 := by decide +kernel
theorem actual1655 (r : LabelGraph.Row) (hr : r ∈ rows1655) : r ∈ blockRows := by
  rw [src1655] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1656 : rows1656 = (r026368.drop 82).take 10 := by decide +kernel
theorem actual1656 (r : LabelGraph.Row) (hr : r ∈ rows1656) : r ∈ blockRows := by
  rw [src1656] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1657 : rows1657 = (r026368.drop 92).take 10 := by decide +kernel
theorem actual1657 (r : LabelGraph.Row) (hr : r ∈ rows1657) : r ∈ blockRows := by
  rw [src1657] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1658 : rows1658 = (r026368.drop 102).take 10 := by decide +kernel
theorem actual1658 (r : LabelGraph.Row) (hr : r ∈ rows1658) : r ∈ blockRows := by
  rw [src1658] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1659 : rows1659 = (r026368.drop 112).take 10 := by decide +kernel
theorem actual1659 (r : LabelGraph.Row) (hr : r ∈ rows1659) : r ∈ blockRows := by
  rw [src1659] at hr
  exact chunk26368 (mem_slice rfl hr)

private theorem src1660 : rows1660 = (r026368.drop 122).take 6 ++ (r026496.drop 0).take 5 := by decide +kernel
theorem actual1660 (r : LabelGraph.Row) (hr : r ∈ rows1660) : r ∈ blockRows := by
  rw [src1660] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk26368 (mem_slice rfl h)) (fun h => chunk26496 (mem_slice rfl h))

private theorem src1661 : rows1661 = (r026496.drop 5).take 15 := by decide +kernel
theorem actual1661 (r : LabelGraph.Row) (hr : r ∈ rows1661) : r ∈ blockRows := by
  rw [src1661] at hr
  exact chunk26496 (mem_slice rfl hr)

private theorem src1662 : rows1662 = (r026496.drop 20).take 7 := by decide +kernel
theorem actual1662 (r : LabelGraph.Row) (hr : r ∈ rows1662) : r ∈ blockRows := by
  rw [src1662] at hr
  exact chunk26496 (mem_slice rfl hr)

private theorem src1663 : rows1663 = (r026496.drop 27).take 16 := by decide +kernel
theorem actual1663 (r : LabelGraph.Row) (hr : r ∈ rows1663) : r ∈ blockRows := by
  rw [src1663] at hr
  exact chunk26496 (mem_slice rfl hr)

private theorem src1664 : rows1664 = (r026496.drop 43).take 23 := by decide +kernel
theorem actual1664 (r : LabelGraph.Row) (hr : r ∈ rows1664) : r ∈ blockRows := by
  rw [src1664] at hr
  exact chunk26496 (mem_slice rfl hr)

private theorem src1665 : rows1665 = (r026496.drop 66).take 13 := by decide +kernel
theorem actual1665 (r : LabelGraph.Row) (hr : r ∈ rows1665) : r ∈ blockRows := by
  rw [src1665] at hr
  exact chunk26496 (mem_slice rfl hr)

private theorem src1666 : rows1666 = (r026496.drop 79).take 16 := by decide +kernel
theorem actual1666 (r : LabelGraph.Row) (hr : r ∈ rows1666) : r ∈ blockRows := by
  rw [src1666] at hr
  exact chunk26496 (mem_slice rfl hr)

private theorem src1667 : rows1667 = (r026496.drop 95).take 23 := by decide +kernel
theorem actual1667 (r : LabelGraph.Row) (hr : r ∈ rows1667) : r ∈ blockRows := by
  rw [src1667] at hr
  exact chunk26496 (mem_slice rfl hr)

private theorem src1834 : rows1834 = (r029184.drop 16).take 23 := by decide +kernel
theorem actual1834 (r : LabelGraph.Row) (hr : r ∈ rows1834) : r ∈ blockRows := by
  rw [src1834] at hr
  exact chunk29184 (mem_slice rfl hr)

private theorem src1835 : rows1835 = (r029184.drop 39).take 16 := by decide +kernel
theorem actual1835 (r : LabelGraph.Row) (hr : r ∈ rows1835) : r ∈ blockRows := by
  rw [src1835] at hr
  exact chunk29184 (mem_slice rfl hr)

private theorem src1836 : rows1836 = (r029184.drop 55).take 13 := by decide +kernel
theorem actual1836 (r : LabelGraph.Row) (hr : r ∈ rows1836) : r ∈ blockRows := by
  rw [src1836] at hr
  exact chunk29184 (mem_slice rfl hr)

private theorem src1837 : rows1837 = (r029184.drop 68).take 23 := by decide +kernel
theorem actual1837 (r : LabelGraph.Row) (hr : r ∈ rows1837) : r ∈ blockRows := by
  rw [src1837] at hr
  exact chunk29184 (mem_slice rfl hr)

private theorem src1838 : rows1838 = (r029184.drop 91).take 16 := by decide +kernel
theorem actual1838 (r : LabelGraph.Row) (hr : r ∈ rows1838) : r ∈ blockRows := by
  rw [src1838] at hr
  exact chunk29184 (mem_slice rfl hr)

private theorem src1839 : rows1839 = (r029184.drop 107).take 7 := by decide +kernel
theorem actual1839 (r : LabelGraph.Row) (hr : r ∈ rows1839) : r ∈ blockRows := by
  rw [src1839] at hr
  exact chunk29184 (mem_slice rfl hr)

private theorem src1840 : rows1840 = (r029184.drop 114).take 14 ++ (r029312.drop 0).take 1 := by decide +kernel
theorem actual1840 (r : LabelGraph.Row) (hr : r ∈ rows1840) : r ∈ blockRows := by
  rw [src1840] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk29184 (mem_slice rfl h)) (fun h => chunk29312 (mem_slice rfl h))

private theorem src1841 : rows1841 = (r029312.drop 1).take 11 := by decide +kernel
theorem actual1841 (r : LabelGraph.Row) (hr : r ∈ rows1841) : r ∈ blockRows := by
  rw [src1841] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1842 : rows1842 = (r029312.drop 12).take 10 := by decide +kernel
theorem actual1842 (r : LabelGraph.Row) (hr : r ∈ rows1842) : r ∈ blockRows := by
  rw [src1842] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1843 : rows1843 = (r029312.drop 22).take 10 := by decide +kernel
theorem actual1843 (r : LabelGraph.Row) (hr : r ∈ rows1843) : r ∈ blockRows := by
  rw [src1843] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1844 : rows1844 = (r029312.drop 32).take 10 := by decide +kernel
theorem actual1844 (r : LabelGraph.Row) (hr : r ∈ rows1844) : r ∈ blockRows := by
  rw [src1844] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1845 : rows1845 = (r029312.drop 42).take 10 := by decide +kernel
theorem actual1845 (r : LabelGraph.Row) (hr : r ∈ rows1845) : r ∈ blockRows := by
  rw [src1845] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1846 : rows1846 = (r029312.drop 52).take 11 := by decide +kernel
theorem actual1846 (r : LabelGraph.Row) (hr : r ∈ rows1846) : r ∈ blockRows := by
  rw [src1846] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1847 : rows1847 = (r029312.drop 63).take 10 := by decide +kernel
theorem actual1847 (r : LabelGraph.Row) (hr : r ∈ rows1847) : r ∈ blockRows := by
  rw [src1847] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1848 : rows1848 = (r029312.drop 73).take 10 := by decide +kernel
theorem actual1848 (r : LabelGraph.Row) (hr : r ∈ rows1848) : r ∈ blockRows := by
  rw [src1848] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1849 : rows1849 = (r029312.drop 83).take 10 := by decide +kernel
theorem actual1849 (r : LabelGraph.Row) (hr : r ∈ rows1849) : r ∈ blockRows := by
  rw [src1849] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1850 : rows1850 = (r029312.drop 93).take 10 := by decide +kernel
theorem actual1850 (r : LabelGraph.Row) (hr : r ∈ rows1850) : r ∈ blockRows := by
  rw [src1850] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1851 : rows1851 = (r029312.drop 103).take 11 := by decide +kernel
theorem actual1851 (r : LabelGraph.Row) (hr : r ∈ rows1851) : r ∈ blockRows := by
  rw [src1851] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1852 : rows1852 = (r029312.drop 114).take 10 := by decide +kernel
theorem actual1852 (r : LabelGraph.Row) (hr : r ∈ rows1852) : r ∈ blockRows := by
  rw [src1852] at hr
  exact chunk29312 (mem_slice rfl hr)

private theorem src1853 : rows1853 = (r029312.drop 124).take 4 ++ (r029440.drop 0).take 6 := by decide +kernel
theorem actual1853 (r : LabelGraph.Row) (hr : r ∈ rows1853) : r ∈ blockRows := by
  rw [src1853] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk29312 (mem_slice rfl h)) (fun h => chunk29440 (mem_slice rfl h))

private theorem src1854 : rows1854 = (r029440.drop 6).take 10 := by decide +kernel
theorem actual1854 (r : LabelGraph.Row) (hr : r ∈ rows1854) : r ∈ blockRows := by
  rw [src1854] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1855 : rows1855 = (r029440.drop 16).take 10 := by decide +kernel
theorem actual1855 (r : LabelGraph.Row) (hr : r ∈ rows1855) : r ∈ blockRows := by
  rw [src1855] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1856 : rows1856 = (r029440.drop 26).take 11 := by decide +kernel
theorem actual1856 (r : LabelGraph.Row) (hr : r ∈ rows1856) : r ∈ blockRows := by
  rw [src1856] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1857 : rows1857 = (r029440.drop 37).take 10 := by decide +kernel
theorem actual1857 (r : LabelGraph.Row) (hr : r ∈ rows1857) : r ∈ blockRows := by
  rw [src1857] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1858 : rows1858 = (r029440.drop 47).take 10 := by decide +kernel
theorem actual1858 (r : LabelGraph.Row) (hr : r ∈ rows1858) : r ∈ blockRows := by
  rw [src1858] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1859 : rows1859 = (r029440.drop 57).take 10 := by decide +kernel
theorem actual1859 (r : LabelGraph.Row) (hr : r ∈ rows1859) : r ∈ blockRows := by
  rw [src1859] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1860 : rows1860 = (r029440.drop 67).take 10 := by decide +kernel
theorem actual1860 (r : LabelGraph.Row) (hr : r ∈ rows1860) : r ∈ blockRows := by
  rw [src1860] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1861 : rows1861 = (r029440.drop 77).take 12 := by decide +kernel
theorem actual1861 (r : LabelGraph.Row) (hr : r ∈ rows1861) : r ∈ blockRows := by
  rw [src1861] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1862 : rows1862 = (r029440.drop 89).take 9 := by decide +kernel
theorem actual1862 (r : LabelGraph.Row) (hr : r ∈ rows1862) : r ∈ blockRows := by
  rw [src1862] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1863 : rows1863 = (r029440.drop 98).take 9 := by decide +kernel
theorem actual1863 (r : LabelGraph.Row) (hr : r ∈ rows1863) : r ∈ blockRows := by
  rw [src1863] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1864 : rows1864 = (r029440.drop 107).take 9 := by decide +kernel
theorem actual1864 (r : LabelGraph.Row) (hr : r ∈ rows1864) : r ∈ blockRows := by
  rw [src1864] at hr
  exact chunk29440 (mem_slice rfl hr)

private theorem src1865 : rows1865 = (r029440.drop 116).take 9 := by decide +kernel
theorem actual1865 (r : LabelGraph.Row) (hr : r ∈ rows1865) : r ∈ blockRows := by
  rw [src1865] at hr
  exact chunk29440 (mem_slice rfl hr)

theorem refl1636 : ∀ r ∈ rows1636, ∃ q ∈ rows1865, MirrorRow r q :=
  reflectRow_reached rows1636 rows1865 (by decide +kernel)

theorem refl1637 : ∀ r ∈ rows1637, ∃ q ∈ rows1864, MirrorRow r q :=
  reflectRow_reached rows1637 rows1864 (by decide +kernel)

theorem refl1638 : ∀ r ∈ rows1638, ∃ q ∈ rows1863, MirrorRow r q :=
  reflectRow_reached rows1638 rows1863 (by decide +kernel)

theorem refl1639 : ∀ r ∈ rows1639, ∃ q ∈ rows1862, MirrorRow r q :=
  reflectRow_reached rows1639 rows1862 (by decide +kernel)

theorem refl1640 : ∀ r ∈ rows1640, ∃ q ∈ rows1861, MirrorRow r q :=
  reflectRow_reached rows1640 rows1861 (by decide +kernel)

theorem refl1641 : ∀ r ∈ rows1641, ∃ q ∈ rows1860, MirrorRow r q :=
  reflectRow_reached rows1641 rows1860 (by decide +kernel)

theorem refl1642 : ∀ r ∈ rows1642, ∃ q ∈ rows1859, MirrorRow r q :=
  reflectRow_reached rows1642 rows1859 (by decide +kernel)

theorem refl1643 : ∀ r ∈ rows1643, ∃ q ∈ rows1858, MirrorRow r q :=
  reflectRow_reached rows1643 rows1858 (by decide +kernel)

theorem refl1644 : ∀ r ∈ rows1644, ∃ q ∈ rows1857, MirrorRow r q :=
  reflectRow_reached rows1644 rows1857 (by decide +kernel)

theorem refl1645 : ∀ r ∈ rows1645, ∃ q ∈ rows1856, MirrorRow r q :=
  reflectRow_reached rows1645 rows1856 (by decide +kernel)

theorem refl1646 : ∀ r ∈ rows1646, ∃ q ∈ rows1855, MirrorRow r q :=
  reflectRow_reached rows1646 rows1855 (by decide +kernel)

theorem refl1647 : ∀ r ∈ rows1647, ∃ q ∈ rows1854, MirrorRow r q :=
  reflectRow_reached rows1647 rows1854 (by decide +kernel)

theorem refl1648 : ∀ r ∈ rows1648, ∃ q ∈ rows1853, MirrorRow r q :=
  reflectRow_reached rows1648 rows1853 (by decide +kernel)

theorem refl1649 : ∀ r ∈ rows1649, ∃ q ∈ rows1852, MirrorRow r q :=
  reflectRow_reached rows1649 rows1852 (by decide +kernel)

theorem refl1650 : ∀ r ∈ rows1650, ∃ q ∈ rows1851, MirrorRow r q :=
  reflectRow_reached rows1650 rows1851 (by decide +kernel)

theorem refl1651 : ∀ r ∈ rows1651, ∃ q ∈ rows1850, MirrorRow r q :=
  reflectRow_reached rows1651 rows1850 (by decide +kernel)

theorem refl1652 : ∀ r ∈ rows1652, ∃ q ∈ rows1849, MirrorRow r q :=
  reflectRow_reached rows1652 rows1849 (by decide +kernel)

theorem refl1653 : ∀ r ∈ rows1653, ∃ q ∈ rows1848, MirrorRow r q :=
  reflectRow_reached rows1653 rows1848 (by decide +kernel)

theorem refl1654 : ∀ r ∈ rows1654, ∃ q ∈ rows1847, MirrorRow r q :=
  reflectRow_reached rows1654 rows1847 (by decide +kernel)

theorem refl1655 : ∀ r ∈ rows1655, ∃ q ∈ rows1846, MirrorRow r q :=
  reflectRow_reached rows1655 rows1846 (by decide +kernel)

theorem refl1656 : ∀ r ∈ rows1656, ∃ q ∈ rows1845, MirrorRow r q :=
  reflectRow_reached rows1656 rows1845 (by decide +kernel)

theorem refl1657 : ∀ r ∈ rows1657, ∃ q ∈ rows1844, MirrorRow r q :=
  reflectRow_reached rows1657 rows1844 (by decide +kernel)

theorem refl1658 : ∀ r ∈ rows1658, ∃ q ∈ rows1843, MirrorRow r q :=
  reflectRow_reached rows1658 rows1843 (by decide +kernel)

theorem refl1659 : ∀ r ∈ rows1659, ∃ q ∈ rows1842, MirrorRow r q :=
  reflectRow_reached rows1659 rows1842 (by decide +kernel)

theorem refl1660 : ∀ r ∈ rows1660, ∃ q ∈ rows1841, MirrorRow r q :=
  reflectRow_reached rows1660 rows1841 (by decide +kernel)

theorem refl1661 : ∀ r ∈ rows1661, ∃ q ∈ rows1840, MirrorRow r q :=
  reflectRow_reached rows1661 rows1840 (by decide +kernel)

theorem refl1662 : ∀ r ∈ rows1662, ∃ q ∈ rows1839, MirrorRow r q :=
  reflectRow_reached rows1662 rows1839 (by decide +kernel)

theorem refl1663 : ∀ r ∈ rows1663, ∃ q ∈ rows1838, MirrorRow r q :=
  reflectRow_reached rows1663 rows1838 (by decide +kernel)

theorem refl1664 : ∀ r ∈ rows1664, ∃ q ∈ rows1837, MirrorRow r q :=
  reflectRow_reached rows1664 rows1837 (by decide +kernel)

theorem refl1665 : ∀ r ∈ rows1665, ∃ q ∈ rows1836, MirrorRow r q :=
  reflectRow_reached rows1665 rows1836 (by decide +kernel)

theorem refl1666 : ∀ r ∈ rows1666, ∃ q ∈ rows1835, MirrorRow r q :=
  reflectRow_reached rows1666 rows1835 (by decide +kernel)

theorem refl1667 : ∀ r ∈ rows1667, ∃ q ∈ rows1834, MirrorRow r q :=
  reflectRow_reached rows1667 rows1834 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1636 : RangePair 1636 1637 :=
  onePair 1636 (pair_covered ret_all_complete scope ranks1636 linked (by decide +kernel) 1636 22 (by decide)
    rows1636 rows1865 actual1636 actual1865 refl1636 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1636))

private theorem pair1637 : RangePair 1637 1638 :=
  onePair 1637 (pair_covered ret_all_complete scope ranks1637 linked (by decide +kernel) 1637 22 (by decide)
    rows1637 rows1864 actual1637 actual1864 refl1637 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1637))

private theorem pair1638 : RangePair 1638 1639 :=
  onePair 1638 (pair_covered ret_all_complete scope ranks1638 linked (by decide +kernel) 1638 22 (by decide)
    rows1638 rows1863 actual1638 actual1863 refl1638 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1638))

private theorem pair1639 : RangePair 1639 1640 :=
  onePair 1639 (pair_covered ret_all_complete scope ranks1639 linked (by decide +kernel) 1639 22 (by decide)
    rows1639 rows1862 actual1639 actual1862 refl1639 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1639))

private theorem pair1640 : RangePair 1640 1641 :=
  onePair 1640 (pair_covered ret_all_complete scope ranks1640 linked (by decide +kernel) 1640 22 (by decide)
    rows1640 rows1861 actual1640 actual1861 refl1640 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1640))

private theorem pair1641 : RangePair 1641 1642 :=
  onePair 1641 (pair_covered ret_all_complete scope ranks1641 linked (by decide +kernel) 1641 22 (by decide)
    rows1641 rows1860 actual1641 actual1860 refl1641 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1641))

private theorem pair1642 : RangePair 1642 1643 :=
  onePair 1642 (pair_covered ret_all_complete scope ranks1642 linked (by decide +kernel) 1642 22 (by decide)
    rows1642 rows1859 actual1642 actual1859 refl1642 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1642))

private theorem pair1643 : RangePair 1643 1644 :=
  onePair 1643 (pair_covered ret_all_complete scope ranks1643 linked (by decide +kernel) 1643 22 (by decide)
    rows1643 rows1858 actual1643 actual1858 refl1643 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1643))

private theorem pair1644 : RangePair 1644 1645 :=
  onePair 1644 (pair_covered ret_all_complete scope ranks1644 linked (by decide +kernel) 1644 22 (by decide)
    rows1644 rows1857 actual1644 actual1857 refl1644 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1644))

private theorem pair1645 : RangePair 1645 1646 :=
  onePair 1645 (pair_covered ret_all_complete scope ranks1645 linked (by decide +kernel) 1645 22 (by decide)
    rows1645 rows1856 actual1645 actual1856 refl1645 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1645))

private theorem pair1646 : RangePair 1646 1647 :=
  onePair 1646 (pair_covered ret_all_complete scope ranks1646 linked (by decide +kernel) 1646 22 (by decide)
    rows1646 rows1855 actual1646 actual1855 refl1646 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1646))

private theorem pair1647 : RangePair 1647 1648 :=
  onePair 1647 (pair_covered ret_all_complete scope ranks1647 linked (by decide +kernel) 1647 22 (by decide)
    rows1647 rows1854 actual1647 actual1854 refl1647 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1647))

private theorem pair1648 : RangePair 1648 1649 :=
  onePair 1648 (pair_covered ret_all_complete scope ranks1648 linked (by decide +kernel) 1648 22 (by decide)
    rows1648 rows1853 actual1648 actual1853 refl1648 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1648))

private theorem pair1649 : RangePair 1649 1650 :=
  onePair 1649 (pair_covered ret_all_complete scope ranks1649 linked (by decide +kernel) 1649 22 (by decide)
    rows1649 rows1852 actual1649 actual1852 refl1649 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1649))

private theorem pair1650 : RangePair 1650 1651 :=
  onePair 1650 (pair_covered ret_all_complete scope ranks1650 linked (by decide +kernel) 1650 22 (by decide)
    rows1650 rows1851 actual1650 actual1851 refl1650 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1650))

private theorem pair1651 : RangePair 1651 1652 :=
  onePair 1651 (pair_covered ret_all_complete scope ranks1651 linked (by decide +kernel) 1651 22 (by decide)
    rows1651 rows1850 actual1651 actual1850 refl1651 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1651))

private theorem pair1652 : RangePair 1652 1653 :=
  onePair 1652 (pair_covered ret_all_complete scope ranks1652 linked (by decide +kernel) 1652 22 (by decide)
    rows1652 rows1849 actual1652 actual1849 refl1652 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1652))

private theorem pair1653 : RangePair 1653 1654 :=
  onePair 1653 (pair_covered ret_all_complete scope ranks1653 linked (by decide +kernel) 1653 22 (by decide)
    rows1653 rows1848 actual1653 actual1848 refl1653 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1653))

private theorem pair1654 : RangePair 1654 1655 :=
  onePair 1654 (pair_covered ret_all_complete scope ranks1654 linked (by decide +kernel) 1654 22 (by decide)
    rows1654 rows1847 actual1654 actual1847 refl1654 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1654))

private theorem pair1655 : RangePair 1655 1656 :=
  onePair 1655 (pair_covered ret_all_complete scope ranks1655 linked (by decide +kernel) 1655 22 (by decide)
    rows1655 rows1846 actual1655 actual1846 refl1655 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1655))

private theorem pair1656 : RangePair 1656 1657 :=
  onePair 1656 (pair_covered ret_all_complete scope ranks1656 linked (by decide +kernel) 1656 22 (by decide)
    rows1656 rows1845 actual1656 actual1845 refl1656 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1656))

private theorem pair1657 : RangePair 1657 1658 :=
  onePair 1657 (pair_covered ret_all_complete scope ranks1657 linked (by decide +kernel) 1657 22 (by decide)
    rows1657 rows1844 actual1657 actual1844 refl1657 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1657))

private theorem pair1658 : RangePair 1658 1659 :=
  onePair 1658 (pair_covered ret_all_complete scope ranks1658 linked (by decide +kernel) 1658 22 (by decide)
    rows1658 rows1843 actual1658 actual1843 refl1658 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1658))

private theorem pair1659 : RangePair 1659 1660 :=
  onePair 1659 (pair_covered ret_all_complete scope ranks1659 linked (by decide +kernel) 1659 22 (by decide)
    rows1659 rows1842 actual1659 actual1842 refl1659 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1659))

private theorem pair1660 : RangePair 1660 1661 :=
  onePair 1660 (pair_covered ret_all_complete scope ranks1660 linked (by decide +kernel) 1660 22 (by decide)
    rows1660 rows1841 actual1660 actual1841 refl1660 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1660))

private theorem pair1661 : RangePair 1661 1662 :=
  onePair 1661 (pair_covered ret_all_complete scope ranks1661 linked (by decide +kernel) 1661 22 (by decide)
    rows1661 rows1840 actual1661 actual1840 refl1661 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1661))

private theorem pair1662 : RangePair 1662 1663 :=
  onePair 1662 (pair_covered ret_all_complete scope ranks1662 linked (by decide +kernel) 1662 22 (by decide)
    rows1662 rows1839 actual1662 actual1839 refl1662 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1662))

private theorem pair1663 : RangePair 1663 1664 :=
  onePair 1663 (pair_covered ret_all_complete scope ranks1663 linked (by decide +kernel) 1663 22 (by decide)
    rows1663 rows1838 actual1663 actual1838 refl1663 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1663))

private theorem pair1664 : RangePair 1664 1665 :=
  onePair 1664 (pair_covered ret_all_complete scope ranks1664 linked (by decide +kernel) 1664 22 (by decide)
    rows1664 rows1837 actual1664 actual1837 refl1664 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1664))

private theorem pair1665 : RangePair 1665 1666 :=
  onePair 1665 (pair_covered ret_all_complete scope ranks1665 linked (by decide +kernel) 1665 22 (by decide)
    rows1665 rows1836 actual1665 actual1836 refl1665 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1665))

private theorem pair1666 : RangePair 1666 1667 :=
  onePair 1666 (pair_covered ret_all_complete scope ranks1666 linked (by decide +kernel) 1666 22 (by decide)
    rows1666 rows1835 actual1666 actual1835 refl1666 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1666))

private theorem pair1667 : RangePair 1667 1668 :=
  onePair 1667 (pair_covered ret_all_complete scope ranks1667 linked (by decide +kernel) 1667 22 (by decide)
    rows1667 rows1834 actual1667 actual1834 refl1667 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1667))

theorem complete : RangePair 1636 1668 := 
  (joinPair (joinPair (joinPair (joinPair (joinPair pair1636 pair1637) (joinPair pair1638 pair1639)) (joinPair (joinPair pair1640 pair1641) (joinPair pair1642 pair1643))) (joinPair (joinPair (joinPair pair1644 pair1645) (joinPair pair1646 pair1647)) (joinPair (joinPair pair1648 pair1649) (joinPair pair1650 pair1651)))) (joinPair (joinPair (joinPair (joinPair pair1652 pair1653) (joinPair pair1654 pair1655)) (joinPair (joinPair pair1656 pair1657) (joinPair pair1658 pair1659))) (joinPair (joinPair (joinPair pair1660 pair1661) (joinPair pair1662 pair1663)) (joinPair (joinPair pair1664 pair1665) (joinPair pair1666 pair1667)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1636_1668
