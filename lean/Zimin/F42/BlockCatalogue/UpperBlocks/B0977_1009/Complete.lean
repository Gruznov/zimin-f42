import Zimin.F42.BlockCatalogue.UpperBlocks.B0977_1009.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0977_1009
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk16768 {r : LabelGraph.Row} (h : r ∈ r016768) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk16896 {r : LabelGraph.Row} (h : r ∈ r016896) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk17024 {r : LabelGraph.Row} (h : r ∈ r017024) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk17152 {r : LabelGraph.Row} (h : r ∈ r017152) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk38528 {r : LabelGraph.Row} (h : r ∈ r038528) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk38656 {r : LabelGraph.Row} (h : r ∈ r038656) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk38784 {r : LabelGraph.Row} (h : r ∈ r038784) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk38912 {r : LabelGraph.Row} (h : r ∈ r038912) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src977 : rows977 = (r016768.drop 23).take 9 := by decide +kernel
theorem actual977 (r : LabelGraph.Row) (hr : r ∈ rows977) : r ∈ blockRows := by
  rw [src977] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src978 : rows978 = (r016768.drop 32).take 9 := by decide +kernel
theorem actual978 (r : LabelGraph.Row) (hr : r ∈ rows978) : r ∈ blockRows := by
  rw [src978] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src979 : rows979 = (r016768.drop 41).take 10 := by decide +kernel
theorem actual979 (r : LabelGraph.Row) (hr : r ∈ rows979) : r ∈ blockRows := by
  rw [src979] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src980 : rows980 = (r016768.drop 51).take 10 := by decide +kernel
theorem actual980 (r : LabelGraph.Row) (hr : r ∈ rows980) : r ∈ blockRows := by
  rw [src980] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src981 : rows981 = (r016768.drop 61).take 10 := by decide +kernel
theorem actual981 (r : LabelGraph.Row) (hr : r ∈ rows981) : r ∈ blockRows := by
  rw [src981] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src982 : rows982 = (r016768.drop 71).take 10 := by decide +kernel
theorem actual982 (r : LabelGraph.Row) (hr : r ∈ rows982) : r ∈ blockRows := by
  rw [src982] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src983 : rows983 = (r016768.drop 81).take 11 := by decide +kernel
theorem actual983 (r : LabelGraph.Row) (hr : r ∈ rows983) : r ∈ blockRows := by
  rw [src983] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src984 : rows984 = (r016768.drop 92).take 10 := by decide +kernel
theorem actual984 (r : LabelGraph.Row) (hr : r ∈ rows984) : r ∈ blockRows := by
  rw [src984] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src985 : rows985 = (r016768.drop 102).take 10 := by decide +kernel
theorem actual985 (r : LabelGraph.Row) (hr : r ∈ rows985) : r ∈ blockRows := by
  rw [src985] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src986 : rows986 = (r016768.drop 112).take 10 := by decide +kernel
theorem actual986 (r : LabelGraph.Row) (hr : r ∈ rows986) : r ∈ blockRows := by
  rw [src986] at hr
  exact chunk16768 (mem_slice rfl hr)

private theorem src987 : rows987 = (r016768.drop 122).take 6 ++ (r016896.drop 0).take 4 := by decide +kernel
theorem actual987 (r : LabelGraph.Row) (hr : r ∈ rows987) : r ∈ blockRows := by
  rw [src987] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk16768 (mem_slice rfl h)) (fun h => chunk16896 (mem_slice rfl h))

private theorem src988 : rows988 = (r016896.drop 4).take 11 := by decide +kernel
theorem actual988 (r : LabelGraph.Row) (hr : r ∈ rows988) : r ∈ blockRows := by
  rw [src988] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src989 : rows989 = (r016896.drop 15).take 10 := by decide +kernel
theorem actual989 (r : LabelGraph.Row) (hr : r ∈ rows989) : r ∈ blockRows := by
  rw [src989] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src990 : rows990 = (r016896.drop 25).take 10 := by decide +kernel
theorem actual990 (r : LabelGraph.Row) (hr : r ∈ rows990) : r ∈ blockRows := by
  rw [src990] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src991 : rows991 = (r016896.drop 35).take 10 := by decide +kernel
theorem actual991 (r : LabelGraph.Row) (hr : r ∈ rows991) : r ∈ blockRows := by
  rw [src991] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src992 : rows992 = (r016896.drop 45).take 10 := by decide +kernel
theorem actual992 (r : LabelGraph.Row) (hr : r ∈ rows992) : r ∈ blockRows := by
  rw [src992] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src993 : rows993 = (r016896.drop 55).take 11 := by decide +kernel
theorem actual993 (r : LabelGraph.Row) (hr : r ∈ rows993) : r ∈ blockRows := by
  rw [src993] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src994 : rows994 = (r016896.drop 66).take 10 := by decide +kernel
theorem actual994 (r : LabelGraph.Row) (hr : r ∈ rows994) : r ∈ blockRows := by
  rw [src994] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src995 : rows995 = (r016896.drop 76).take 10 := by decide +kernel
theorem actual995 (r : LabelGraph.Row) (hr : r ∈ rows995) : r ∈ blockRows := by
  rw [src995] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src996 : rows996 = (r016896.drop 86).take 10 := by decide +kernel
theorem actual996 (r : LabelGraph.Row) (hr : r ∈ rows996) : r ∈ blockRows := by
  rw [src996] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src997 : rows997 = (r016896.drop 96).take 10 := by decide +kernel
theorem actual997 (r : LabelGraph.Row) (hr : r ∈ rows997) : r ∈ blockRows := by
  rw [src997] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src998 : rows998 = (r016896.drop 106).take 11 := by decide +kernel
theorem actual998 (r : LabelGraph.Row) (hr : r ∈ rows998) : r ∈ blockRows := by
  rw [src998] at hr
  exact chunk16896 (mem_slice rfl hr)

private theorem src999 : rows999 = (r016896.drop 117).take 11 ++ (r017024.drop 0).take 2 := by decide +kernel
theorem actual999 (r : LabelGraph.Row) (hr : r ∈ rows999) : r ∈ blockRows := by
  rw [src999] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk16896 (mem_slice rfl h)) (fun h => chunk17024 (mem_slice rfl h))

private theorem src1000 : rows1000 = (r017024.drop 2).take 23 := by decide +kernel
theorem actual1000 (r : LabelGraph.Row) (hr : r ∈ rows1000) : r ∈ blockRows := by
  rw [src1000] at hr
  exact chunk17024 (mem_slice rfl hr)

private theorem src1001 : rows1001 = (r017024.drop 25).take 16 := by decide +kernel
theorem actual1001 (r : LabelGraph.Row) (hr : r ∈ rows1001) : r ∈ blockRows := by
  rw [src1001] at hr
  exact chunk17024 (mem_slice rfl hr)

private theorem src1002 : rows1002 = (r017024.drop 41).take 13 := by decide +kernel
theorem actual1002 (r : LabelGraph.Row) (hr : r ∈ rows1002) : r ∈ blockRows := by
  rw [src1002] at hr
  exact chunk17024 (mem_slice rfl hr)

private theorem src1003 : rows1003 = (r017024.drop 54).take 23 := by decide +kernel
theorem actual1003 (r : LabelGraph.Row) (hr : r ∈ rows1003) : r ∈ blockRows := by
  rw [src1003] at hr
  exact chunk17024 (mem_slice rfl hr)

private theorem src1004 : rows1004 = (r017024.drop 77).take 16 := by decide +kernel
theorem actual1004 (r : LabelGraph.Row) (hr : r ∈ rows1004) : r ∈ blockRows := by
  rw [src1004] at hr
  exact chunk17024 (mem_slice rfl hr)

private theorem src1005 : rows1005 = (r017024.drop 93).take 13 := by decide +kernel
theorem actual1005 (r : LabelGraph.Row) (hr : r ∈ rows1005) : r ∈ blockRows := by
  rw [src1005] at hr
  exact chunk17024 (mem_slice rfl hr)

private theorem src1006 : rows1006 = (r017024.drop 106).take 22 ++ (r017152.drop 0).take 1 := by decide +kernel
theorem actual1006 (r : LabelGraph.Row) (hr : r ∈ rows1006) : r ∈ blockRows := by
  rw [src1006] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk17024 (mem_slice rfl h)) (fun h => chunk17152 (mem_slice rfl h))

private theorem src1007 : rows1007 = (r017152.drop 1).take 16 := by decide +kernel
theorem actual1007 (r : LabelGraph.Row) (hr : r ∈ rows1007) : r ∈ blockRows := by
  rw [src1007] at hr
  exact chunk17152 (mem_slice rfl hr)

private theorem src1008 : rows1008 = (r017152.drop 17).take 13 := by decide +kernel
theorem actual1008 (r : LabelGraph.Row) (hr : r ∈ rows1008) : r ∈ blockRows := by
  rw [src1008] at hr
  exact chunk17152 (mem_slice rfl hr)

private theorem src2493 : rows2493 = (r038528.drop 104).take 13 := by decide +kernel
theorem actual2493 (r : LabelGraph.Row) (hr : r ∈ rows2493) : r ∈ blockRows := by
  rw [src2493] at hr
  exact chunk38528 (mem_slice rfl hr)

private theorem src2494 : rows2494 = (r038528.drop 117).take 11 ++ (r038656.drop 0).take 5 := by decide +kernel
theorem actual2494 (r : LabelGraph.Row) (hr : r ∈ rows2494) : r ∈ blockRows := by
  rw [src2494] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk38528 (mem_slice rfl h)) (fun h => chunk38656 (mem_slice rfl h))

private theorem src2495 : rows2495 = (r038656.drop 5).take 23 := by decide +kernel
theorem actual2495 (r : LabelGraph.Row) (hr : r ∈ rows2495) : r ∈ blockRows := by
  rw [src2495] at hr
  exact chunk38656 (mem_slice rfl hr)

private theorem src2496 : rows2496 = (r038656.drop 28).take 13 := by decide +kernel
theorem actual2496 (r : LabelGraph.Row) (hr : r ∈ rows2496) : r ∈ blockRows := by
  rw [src2496] at hr
  exact chunk38656 (mem_slice rfl hr)

private theorem src2497 : rows2497 = (r038656.drop 41).take 16 := by decide +kernel
theorem actual2497 (r : LabelGraph.Row) (hr : r ∈ rows2497) : r ∈ blockRows := by
  rw [src2497] at hr
  exact chunk38656 (mem_slice rfl hr)

private theorem src2498 : rows2498 = (r038656.drop 57).take 23 := by decide +kernel
theorem actual2498 (r : LabelGraph.Row) (hr : r ∈ rows2498) : r ∈ blockRows := by
  rw [src2498] at hr
  exact chunk38656 (mem_slice rfl hr)

private theorem src2499 : rows2499 = (r038656.drop 80).take 13 := by decide +kernel
theorem actual2499 (r : LabelGraph.Row) (hr : r ∈ rows2499) : r ∈ blockRows := by
  rw [src2499] at hr
  exact chunk38656 (mem_slice rfl hr)

private theorem src2500 : rows2500 = (r038656.drop 93).take 16 := by decide +kernel
theorem actual2500 (r : LabelGraph.Row) (hr : r ∈ rows2500) : r ∈ blockRows := by
  rw [src2500] at hr
  exact chunk38656 (mem_slice rfl hr)

private theorem src2501 : rows2501 = (r038656.drop 109).take 19 ++ (r038784.drop 0).take 4 := by decide +kernel
theorem actual2501 (r : LabelGraph.Row) (hr : r ∈ rows2501) : r ∈ blockRows := by
  rw [src2501] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk38656 (mem_slice rfl h)) (fun h => chunk38784 (mem_slice rfl h))

private theorem src2502 : rows2502 = (r038784.drop 4).take 13 := by decide +kernel
theorem actual2502 (r : LabelGraph.Row) (hr : r ∈ rows2502) : r ∈ blockRows := by
  rw [src2502] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2503 : rows2503 = (r038784.drop 17).take 11 := by decide +kernel
theorem actual2503 (r : LabelGraph.Row) (hr : r ∈ rows2503) : r ∈ blockRows := by
  rw [src2503] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2504 : rows2504 = (r038784.drop 28).take 10 := by decide +kernel
theorem actual2504 (r : LabelGraph.Row) (hr : r ∈ rows2504) : r ∈ blockRows := by
  rw [src2504] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2505 : rows2505 = (r038784.drop 38).take 10 := by decide +kernel
theorem actual2505 (r : LabelGraph.Row) (hr : r ∈ rows2505) : r ∈ blockRows := by
  rw [src2505] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2506 : rows2506 = (r038784.drop 48).take 10 := by decide +kernel
theorem actual2506 (r : LabelGraph.Row) (hr : r ∈ rows2506) : r ∈ blockRows := by
  rw [src2506] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2507 : rows2507 = (r038784.drop 58).take 10 := by decide +kernel
theorem actual2507 (r : LabelGraph.Row) (hr : r ∈ rows2507) : r ∈ blockRows := by
  rw [src2507] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2508 : rows2508 = (r038784.drop 68).take 11 := by decide +kernel
theorem actual2508 (r : LabelGraph.Row) (hr : r ∈ rows2508) : r ∈ blockRows := by
  rw [src2508] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2509 : rows2509 = (r038784.drop 79).take 10 := by decide +kernel
theorem actual2509 (r : LabelGraph.Row) (hr : r ∈ rows2509) : r ∈ blockRows := by
  rw [src2509] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2510 : rows2510 = (r038784.drop 89).take 10 := by decide +kernel
theorem actual2510 (r : LabelGraph.Row) (hr : r ∈ rows2510) : r ∈ blockRows := by
  rw [src2510] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2511 : rows2511 = (r038784.drop 99).take 10 := by decide +kernel
theorem actual2511 (r : LabelGraph.Row) (hr : r ∈ rows2511) : r ∈ blockRows := by
  rw [src2511] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2512 : rows2512 = (r038784.drop 109).take 10 := by decide +kernel
theorem actual2512 (r : LabelGraph.Row) (hr : r ∈ rows2512) : r ∈ blockRows := by
  rw [src2512] at hr
  exact chunk38784 (mem_slice rfl hr)

private theorem src2513 : rows2513 = (r038784.drop 119).take 9 ++ (r038912.drop 0).take 2 := by decide +kernel
theorem actual2513 (r : LabelGraph.Row) (hr : r ∈ rows2513) : r ∈ blockRows := by
  rw [src2513] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk38784 (mem_slice rfl h)) (fun h => chunk38912 (mem_slice rfl h))

private theorem src2514 : rows2514 = (r038912.drop 2).take 10 := by decide +kernel
theorem actual2514 (r : LabelGraph.Row) (hr : r ∈ rows2514) : r ∈ blockRows := by
  rw [src2514] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2515 : rows2515 = (r038912.drop 12).take 10 := by decide +kernel
theorem actual2515 (r : LabelGraph.Row) (hr : r ∈ rows2515) : r ∈ blockRows := by
  rw [src2515] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2516 : rows2516 = (r038912.drop 22).take 10 := by decide +kernel
theorem actual2516 (r : LabelGraph.Row) (hr : r ∈ rows2516) : r ∈ blockRows := by
  rw [src2516] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2517 : rows2517 = (r038912.drop 32).take 10 := by decide +kernel
theorem actual2517 (r : LabelGraph.Row) (hr : r ∈ rows2517) : r ∈ blockRows := by
  rw [src2517] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2518 : rows2518 = (r038912.drop 42).take 11 := by decide +kernel
theorem actual2518 (r : LabelGraph.Row) (hr : r ∈ rows2518) : r ∈ blockRows := by
  rw [src2518] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2519 : rows2519 = (r038912.drop 53).take 10 := by decide +kernel
theorem actual2519 (r : LabelGraph.Row) (hr : r ∈ rows2519) : r ∈ blockRows := by
  rw [src2519] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2520 : rows2520 = (r038912.drop 63).take 10 := by decide +kernel
theorem actual2520 (r : LabelGraph.Row) (hr : r ∈ rows2520) : r ∈ blockRows := by
  rw [src2520] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2521 : rows2521 = (r038912.drop 73).take 10 := by decide +kernel
theorem actual2521 (r : LabelGraph.Row) (hr : r ∈ rows2521) : r ∈ blockRows := by
  rw [src2521] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2522 : rows2522 = (r038912.drop 83).take 10 := by decide +kernel
theorem actual2522 (r : LabelGraph.Row) (hr : r ∈ rows2522) : r ∈ blockRows := by
  rw [src2522] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2523 : rows2523 = (r038912.drop 93).take 9 := by decide +kernel
theorem actual2523 (r : LabelGraph.Row) (hr : r ∈ rows2523) : r ∈ blockRows := by
  rw [src2523] at hr
  exact chunk38912 (mem_slice rfl hr)

private theorem src2524 : rows2524 = (r038912.drop 102).take 9 := by decide +kernel
theorem actual2524 (r : LabelGraph.Row) (hr : r ∈ rows2524) : r ∈ blockRows := by
  rw [src2524] at hr
  exact chunk38912 (mem_slice rfl hr)

theorem refl977 : ∀ r ∈ rows977, ∃ q ∈ rows2524, MirrorRow r q :=
  reflectRow_reached rows977 rows2524 (by decide +kernel)

theorem refl978 : ∀ r ∈ rows978, ∃ q ∈ rows2523, MirrorRow r q :=
  reflectRow_reached rows978 rows2523 (by decide +kernel)

theorem refl979 : ∀ r ∈ rows979, ∃ q ∈ rows2522, MirrorRow r q :=
  reflectRow_reached rows979 rows2522 (by decide +kernel)

theorem refl980 : ∀ r ∈ rows980, ∃ q ∈ rows2521, MirrorRow r q :=
  reflectRow_reached rows980 rows2521 (by decide +kernel)

theorem refl981 : ∀ r ∈ rows981, ∃ q ∈ rows2520, MirrorRow r q :=
  reflectRow_reached rows981 rows2520 (by decide +kernel)

theorem refl982 : ∀ r ∈ rows982, ∃ q ∈ rows2519, MirrorRow r q :=
  reflectRow_reached rows982 rows2519 (by decide +kernel)

theorem refl983 : ∀ r ∈ rows983, ∃ q ∈ rows2518, MirrorRow r q :=
  reflectRow_reached rows983 rows2518 (by decide +kernel)

theorem refl984 : ∀ r ∈ rows984, ∃ q ∈ rows2517, MirrorRow r q :=
  reflectRow_reached rows984 rows2517 (by decide +kernel)

theorem refl985 : ∀ r ∈ rows985, ∃ q ∈ rows2516, MirrorRow r q :=
  reflectRow_reached rows985 rows2516 (by decide +kernel)

theorem refl986 : ∀ r ∈ rows986, ∃ q ∈ rows2515, MirrorRow r q :=
  reflectRow_reached rows986 rows2515 (by decide +kernel)

theorem refl987 : ∀ r ∈ rows987, ∃ q ∈ rows2514, MirrorRow r q :=
  reflectRow_reached rows987 rows2514 (by decide +kernel)

theorem refl988 : ∀ r ∈ rows988, ∃ q ∈ rows2513, MirrorRow r q :=
  reflectRow_reached rows988 rows2513 (by decide +kernel)

theorem refl989 : ∀ r ∈ rows989, ∃ q ∈ rows2512, MirrorRow r q :=
  reflectRow_reached rows989 rows2512 (by decide +kernel)

theorem refl990 : ∀ r ∈ rows990, ∃ q ∈ rows2511, MirrorRow r q :=
  reflectRow_reached rows990 rows2511 (by decide +kernel)

theorem refl991 : ∀ r ∈ rows991, ∃ q ∈ rows2510, MirrorRow r q :=
  reflectRow_reached rows991 rows2510 (by decide +kernel)

theorem refl992 : ∀ r ∈ rows992, ∃ q ∈ rows2509, MirrorRow r q :=
  reflectRow_reached rows992 rows2509 (by decide +kernel)

theorem refl993 : ∀ r ∈ rows993, ∃ q ∈ rows2508, MirrorRow r q :=
  reflectRow_reached rows993 rows2508 (by decide +kernel)

theorem refl994 : ∀ r ∈ rows994, ∃ q ∈ rows2507, MirrorRow r q :=
  reflectRow_reached rows994 rows2507 (by decide +kernel)

theorem refl995 : ∀ r ∈ rows995, ∃ q ∈ rows2506, MirrorRow r q :=
  reflectRow_reached rows995 rows2506 (by decide +kernel)

theorem refl996 : ∀ r ∈ rows996, ∃ q ∈ rows2505, MirrorRow r q :=
  reflectRow_reached rows996 rows2505 (by decide +kernel)

theorem refl997 : ∀ r ∈ rows997, ∃ q ∈ rows2504, MirrorRow r q :=
  reflectRow_reached rows997 rows2504 (by decide +kernel)

theorem refl998 : ∀ r ∈ rows998, ∃ q ∈ rows2503, MirrorRow r q :=
  reflectRow_reached rows998 rows2503 (by decide +kernel)

theorem refl999 : ∀ r ∈ rows999, ∃ q ∈ rows2502, MirrorRow r q :=
  reflectRow_reached rows999 rows2502 (by decide +kernel)

theorem refl1000 : ∀ r ∈ rows1000, ∃ q ∈ rows2501, MirrorRow r q :=
  reflectRow_reached rows1000 rows2501 (by decide +kernel)

theorem refl1001 : ∀ r ∈ rows1001, ∃ q ∈ rows2500, MirrorRow r q :=
  reflectRow_reached rows1001 rows2500 (by decide +kernel)

theorem refl1002 : ∀ r ∈ rows1002, ∃ q ∈ rows2499, MirrorRow r q :=
  reflectRow_reached rows1002 rows2499 (by decide +kernel)

theorem refl1003 : ∀ r ∈ rows1003, ∃ q ∈ rows2498, MirrorRow r q :=
  reflectRow_reached rows1003 rows2498 (by decide +kernel)

theorem refl1004 : ∀ r ∈ rows1004, ∃ q ∈ rows2497, MirrorRow r q :=
  reflectRow_reached rows1004 rows2497 (by decide +kernel)

theorem refl1005 : ∀ r ∈ rows1005, ∃ q ∈ rows2496, MirrorRow r q :=
  reflectRow_reached rows1005 rows2496 (by decide +kernel)

theorem refl1006 : ∀ r ∈ rows1006, ∃ q ∈ rows2495, MirrorRow r q :=
  reflectRow_reached rows1006 rows2495 (by decide +kernel)

theorem refl1007 : ∀ r ∈ rows1007, ∃ q ∈ rows2494, MirrorRow r q :=
  reflectRow_reached rows1007 rows2494 (by decide +kernel)

theorem refl1008 : ∀ r ∈ rows1008, ∃ q ∈ rows2493, MirrorRow r q :=
  reflectRow_reached rows1008 rows2493 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair977 : RangePair 977 978 :=
  onePair 977 (pair_covered ret_all_complete scope ranks977 linked (by decide +kernel) 977 22 (by decide)
    rows977 rows2524 actual977 actual2524 refl977 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check977))

private theorem pair978 : RangePair 978 979 :=
  onePair 978 (pair_covered ret_all_complete scope ranks978 linked (by decide +kernel) 978 22 (by decide)
    rows978 rows2523 actual978 actual2523 refl978 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check978))

private theorem pair979 : RangePair 979 980 :=
  onePair 979 (pair_covered ret_all_complete scope ranks979 linked (by decide +kernel) 979 22 (by decide)
    rows979 rows2522 actual979 actual2522 refl979 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check979))

private theorem pair980 : RangePair 980 981 :=
  onePair 980 (pair_covered ret_all_complete scope ranks980 linked (by decide +kernel) 980 22 (by decide)
    rows980 rows2521 actual980 actual2521 refl980 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check980))

private theorem pair981 : RangePair 981 982 :=
  onePair 981 (pair_covered ret_all_complete scope ranks981 linked (by decide +kernel) 981 22 (by decide)
    rows981 rows2520 actual981 actual2520 refl981 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check981))

private theorem pair982 : RangePair 982 983 :=
  onePair 982 (pair_covered ret_all_complete scope ranks982 linked (by decide +kernel) 982 22 (by decide)
    rows982 rows2519 actual982 actual2519 refl982 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check982))

private theorem pair983 : RangePair 983 984 :=
  onePair 983 (pair_covered ret_all_complete scope ranks983 linked (by decide +kernel) 983 22 (by decide)
    rows983 rows2518 actual983 actual2518 refl983 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check983))

private theorem pair984 : RangePair 984 985 :=
  onePair 984 (pair_covered ret_all_complete scope ranks984 linked (by decide +kernel) 984 22 (by decide)
    rows984 rows2517 actual984 actual2517 refl984 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check984))

private theorem pair985 : RangePair 985 986 :=
  onePair 985 (pair_covered ret_all_complete scope ranks985 linked (by decide +kernel) 985 22 (by decide)
    rows985 rows2516 actual985 actual2516 refl985 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check985))

private theorem pair986 : RangePair 986 987 :=
  onePair 986 (pair_covered ret_all_complete scope ranks986 linked (by decide +kernel) 986 22 (by decide)
    rows986 rows2515 actual986 actual2515 refl986 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check986))

private theorem pair987 : RangePair 987 988 :=
  onePair 987 (pair_covered ret_all_complete scope ranks987 linked (by decide +kernel) 987 22 (by decide)
    rows987 rows2514 actual987 actual2514 refl987 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check987))

private theorem pair988 : RangePair 988 989 :=
  onePair 988 (pair_covered ret_all_complete scope ranks988 linked (by decide +kernel) 988 22 (by decide)
    rows988 rows2513 actual988 actual2513 refl988 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check988))

private theorem pair989 : RangePair 989 990 :=
  onePair 989 (pair_covered ret_all_complete scope ranks989 linked (by decide +kernel) 989 22 (by decide)
    rows989 rows2512 actual989 actual2512 refl989 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check989))

private theorem pair990 : RangePair 990 991 :=
  onePair 990 (pair_covered ret_all_complete scope ranks990 linked (by decide +kernel) 990 22 (by decide)
    rows990 rows2511 actual990 actual2511 refl990 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check990))

private theorem pair991 : RangePair 991 992 :=
  onePair 991 (pair_covered ret_all_complete scope ranks991 linked (by decide +kernel) 991 22 (by decide)
    rows991 rows2510 actual991 actual2510 refl991 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check991))

private theorem pair992 : RangePair 992 993 :=
  onePair 992 (pair_covered ret_all_complete scope ranks992 linked (by decide +kernel) 992 22 (by decide)
    rows992 rows2509 actual992 actual2509 refl992 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check992))

private theorem pair993 : RangePair 993 994 :=
  onePair 993 (pair_covered ret_all_complete scope ranks993 linked (by decide +kernel) 993 22 (by decide)
    rows993 rows2508 actual993 actual2508 refl993 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check993))

private theorem pair994 : RangePair 994 995 :=
  onePair 994 (pair_covered ret_all_complete scope ranks994 linked (by decide +kernel) 994 22 (by decide)
    rows994 rows2507 actual994 actual2507 refl994 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check994))

private theorem pair995 : RangePair 995 996 :=
  onePair 995 (pair_covered ret_all_complete scope ranks995 linked (by decide +kernel) 995 22 (by decide)
    rows995 rows2506 actual995 actual2506 refl995 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check995))

private theorem pair996 : RangePair 996 997 :=
  onePair 996 (pair_covered ret_all_complete scope ranks996 linked (by decide +kernel) 996 22 (by decide)
    rows996 rows2505 actual996 actual2505 refl996 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check996))

private theorem pair997 : RangePair 997 998 :=
  onePair 997 (pair_covered ret_all_complete scope ranks997 linked (by decide +kernel) 997 22 (by decide)
    rows997 rows2504 actual997 actual2504 refl997 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check997))

private theorem pair998 : RangePair 998 999 :=
  onePair 998 (pair_covered ret_all_complete scope ranks998 linked (by decide +kernel) 998 22 (by decide)
    rows998 rows2503 actual998 actual2503 refl998 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check998))

private theorem pair999 : RangePair 999 1000 :=
  onePair 999 (pair_covered ret_all_complete scope ranks999 linked (by decide +kernel) 999 22 (by decide)
    rows999 rows2502 actual999 actual2502 refl999 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check999))

private theorem pair1000 : RangePair 1000 1001 :=
  onePair 1000 (pair_covered ret_all_complete scope ranks1000 linked (by decide +kernel) 1000 22 (by decide)
    rows1000 rows2501 actual1000 actual2501 refl1000 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1000))

private theorem pair1001 : RangePair 1001 1002 :=
  onePair 1001 (pair_covered ret_all_complete scope ranks1001 linked (by decide +kernel) 1001 22 (by decide)
    rows1001 rows2500 actual1001 actual2500 refl1001 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1001))

private theorem pair1002 : RangePair 1002 1003 :=
  onePair 1002 (pair_covered ret_all_complete scope ranks1002 linked (by decide +kernel) 1002 22 (by decide)
    rows1002 rows2499 actual1002 actual2499 refl1002 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1002))

private theorem pair1003 : RangePair 1003 1004 :=
  onePair 1003 (pair_covered ret_all_complete scope ranks1003 linked (by decide +kernel) 1003 22 (by decide)
    rows1003 rows2498 actual1003 actual2498 refl1003 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1003))

private theorem pair1004 : RangePair 1004 1005 :=
  onePair 1004 (pair_covered ret_all_complete scope ranks1004 linked (by decide +kernel) 1004 22 (by decide)
    rows1004 rows2497 actual1004 actual2497 refl1004 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1004))

private theorem pair1005 : RangePair 1005 1006 :=
  onePair 1005 (pair_covered ret_all_complete scope ranks1005 linked (by decide +kernel) 1005 22 (by decide)
    rows1005 rows2496 actual1005 actual2496 refl1005 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1005))

private theorem pair1006 : RangePair 1006 1007 :=
  onePair 1006 (pair_covered ret_all_complete scope ranks1006 linked (by decide +kernel) 1006 22 (by decide)
    rows1006 rows2495 actual1006 actual2495 refl1006 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1006))

private theorem pair1007 : RangePair 1007 1008 :=
  onePair 1007 (pair_covered ret_all_complete scope ranks1007 linked (by decide +kernel) 1007 22 (by decide)
    rows1007 rows2494 actual1007 actual2494 refl1007 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1007))

private theorem pair1008 : RangePair 1008 1009 :=
  onePair 1008 (pair_covered ret_all_complete scope ranks1008 linked (by decide +kernel) 1008 22 (by decide)
    rows1008 rows2493 actual1008 actual2493 refl1008 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1008))

theorem complete : RangePair 977 1009 := 
  (joinPair (joinPair (joinPair (joinPair (joinPair pair977 pair978) (joinPair pair979 pair980)) (joinPair (joinPair pair981 pair982) (joinPair pair983 pair984))) (joinPair (joinPair (joinPair pair985 pair986) (joinPair pair987 pair988)) (joinPair (joinPair pair989 pair990) (joinPair pair991 pair992)))) (joinPair (joinPair (joinPair (joinPair pair993 pair994) (joinPair pair995 pair996)) (joinPair (joinPair pair997 pair998) (joinPair pair999 pair1000))) (joinPair (joinPair (joinPair pair1001 pair1002) (joinPair pair1003 pair1004)) (joinPair (joinPair pair1005 pair1006) (joinPair pair1007 pair1008)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0977_1009
