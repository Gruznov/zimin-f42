import Zimin.F42.BlockCatalogue.CapacityLookup
import Zimin.F42.BlockCatalogue.UpperMirror

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.FastCover
open Words Zimin.F42 Zimin.F42.BlockWalks

private def lengthBlock0 : List ℕ := [7, 7, 10, 14, 17, 21, 22, 23, 24, 18, 19, 20, 21, 15, 18, 21, 16, 19, 22, 17, 20, 23, 18, 21, 24, 13, 16, 17, 18, 19, 20, 14]
private def lengthBlock1 : List ℕ := [15, 16, 17, 11, 15, 19, 20, 21, 22, 16, 17, 18, 19, 14, 18, 19, 20, 21, 15, 16, 17, 18, 12, 15, 18, 13, 16, 19, 14, 17, 20, 15]
private def lengthBlock2 : List ℕ := [18, 21, 9, 13, 17, 18, 19, 20, 21, 14, 15, 16, 17, 12, 16, 21, 22, 23, 24, 17, 18, 19, 20, 13, 17, 21, 14, 18, 22, 15, 19, 23]
private def lengthBlock3 : List ℕ := [16, 20, 24, 10, 14, 19, 20, 21, 22, 15, 16, 17, 18, 13, 18, 19, 20, 21, 14, 15, 16, 17, 11, 15, 19, 12, 16, 20, 13, 17, 21, 14]
private def lengthBlock4 : List ℕ := [18, 22, 8, 11, 14, 18, 19, 20, 21, 16, 17, 18, 19, 13, 17, 18, 19, 20, 15, 16, 17, 18, 12, 15, 17, 21, 22, 23, 24, 19, 20, 21]
private def lengthBlock5 : List ℕ := [22, 17, 19, 21, 18, 20, 22, 19, 21, 23, 20, 22, 24, 14, 16, 18, 19, 20, 21, 16, 17, 18, 19, 13, 15, 17, 14, 16, 18, 15, 17, 19]
private def lengthBlock6 : List ℕ := [16, 18, 20, 10, 13, 18, 19, 20, 21, 15, 16, 17, 18, 12, 17, 18, 19, 20, 14, 15, 16, 17, 11, 14, 17, 19, 20, 21, 22, 16, 17, 18]
private def lengthBlock7 : List ℕ := [19, 13, 16, 21, 22, 23, 24, 18, 19, 20, 21, 15, 18, 21, 16, 19, 22, 17, 20, 23, 18, 21, 24, 12, 15, 18, 13, 16, 19, 14, 17, 20]
private def lengthBlock8 : List ℕ := [15, 18, 21, 9, 12, 15, 18, 21, 16, 19, 14, 17, 15, 18, 13, 16, 18, 17, 19, 21, 15, 17, 16, 18, 11, 14, 18, 15, 19, 13, 17, 21]
private def lengthBlock9 : List ℕ := [14, 18, 12, 15, 18, 16, 19, 14, 17, 15, 18, 21, 10, 13, 16, 19, 22, 17, 20, 15, 18, 16, 19, 14, 17, 19, 18, 20, 22, 16, 18, 17]
private def lengthBlock10 : List ℕ := [19, 12, 15, 19, 16, 20, 14, 18, 22, 15, 19, 13, 16, 19, 17, 20, 15, 18, 16, 19, 22, 11, 14, 17, 20, 23, 18, 21, 16, 19, 17, 20]
private def lengthBlock11 : List ℕ := [15, 18, 20, 19, 21, 23, 17, 19, 18, 20, 13, 16, 20, 17, 21, 15, 19, 23, 16, 20, 14, 17, 20, 18, 21, 16, 19, 17, 20, 23, 12, 15]
private def lengthBlock12 : List ℕ := [18, 21, 24, 19, 22, 17, 20, 18, 21, 16, 19, 21, 20, 22, 24, 18, 20, 19, 21, 14, 17, 21, 18, 22, 16, 20, 24, 17, 21, 15, 18, 21]
private def lengthBlock13 : List ℕ := [19, 22, 17, 20, 18, 21, 24, 10, 14, 18, 22, 23, 24, 25, 17, 18, 19, 20, 21, 13, 17, 16, 21, 22, 23, 24, 18, 19, 20, 21, 15, 19]
private def lengthBlock14 : List ℕ := [22, 18, 21, 14, 18, 22, 17, 21, 16, 20, 23, 19, 22, 15, 19, 23, 18, 22, 17, 21, 24, 20, 23, 16, 20, 24, 19, 23, 18, 22, 25, 21]
private def lengthBlock15 : List ℕ := [24, 17, 21, 25, 20, 24, 9, 13, 17, 21, 22, 23, 24, 16, 17, 18, 19, 20, 12, 16, 15, 20, 21, 22, 23, 17, 18, 19, 20, 14, 18, 21]
private def lengthBlock16 : List ℕ := [17, 20, 13, 17, 21, 16, 20, 15, 19, 22, 18, 21, 14, 18, 22, 17, 21, 16, 20, 23, 19, 22, 15, 19, 23, 18, 22, 17, 21, 24, 20, 23]
private def lengthBlock17 : List ℕ := [16, 20, 24, 19, 23, 8, 12, 16, 20, 21, 22, 23, 15, 16, 17, 18, 19, 11, 15, 14, 19, 20, 21, 22, 16, 17, 18, 19, 13, 17, 20, 16]
private def lengthBlock18 : List ℕ := [19, 12, 16, 20, 15, 19, 14, 18, 21, 17, 20, 13, 17, 21, 16, 20, 15, 19, 22, 18, 21, 14, 18, 22, 17, 21, 16, 20, 23, 19, 22, 15]
private def lengthBlock19 : List ℕ := [19, 23, 18, 22, 7, 11, 15, 19, 20, 21, 22, 14, 15, 16, 17, 18, 10, 14, 13, 18, 19, 20, 21, 15, 16, 17, 18, 12, 16, 19, 15, 18]
private def lengthBlock20 : List ℕ := [11, 15, 19, 14, 18, 13, 17, 20, 16, 19, 12, 16, 20, 15, 19, 14, 18, 21, 17, 20, 13, 17, 21, 16, 20, 15, 19, 22, 18, 21, 14, 18]
private def lengthBlock21 : List ℕ := [22, 17, 21, 9, 8, 14, 18, 19, 20, 21, 13, 17, 18, 19, 20, 12, 16, 17, 18, 19, 11, 15, 16, 17, 18, 10, 18, 22, 23, 24, 25, 17]
private def lengthBlock22 : List ℕ := [21, 22, 23, 24, 16, 20, 21, 22, 23, 15, 19, 20, 21, 22, 13, 22, 21, 20, 19, 23, 22, 21, 20, 24, 23, 22, 21, 25, 24, 23, 22, 19]
private def lengthBlock23 : List ℕ := [18, 17, 16, 14, 20, 19, 18, 17, 15, 21, 20, 19, 18, 16, 22, 21, 20, 19, 17, 9, 17, 16, 15, 14, 12, 21, 20, 19, 18, 22, 21, 20]
private def lengthBlock24 : List ℕ := [19, 23, 22, 21, 20, 24, 23, 22, 21, 18, 17, 16, 15, 19, 18, 17, 16, 20, 19, 18, 17, 21, 20, 19, 18, 15, 18, 21, 14, 17, 20, 13]
private def lengthBlock25 : List ℕ := [16, 19, 12, 15, 18, 10, 18, 17, 16, 15, 13, 21, 20, 19, 18, 16, 19, 22, 15, 18, 21, 14, 17, 20, 13, 16, 19, 11, 19, 18, 17, 16]
private def lengthBlock26 : List ℕ := [14, 22, 21, 20, 19, 17, 20, 23, 16, 19, 22, 15, 18, 21, 14, 17, 20, 12, 20, 19, 18, 17, 15, 23, 22, 21, 20, 18, 21, 24, 17, 20]
private def lengthBlock27 : List ℕ := [23, 16, 19, 22, 15, 18, 21, 13, 21, 20, 19, 18, 16, 24, 23, 22, 21, 8, 7, 13, 18, 19, 20, 21, 12, 17, 18, 19, 20, 11, 16, 17]
private def lengthBlock28 : List ℕ := [18, 19, 10, 15, 16, 17, 18, 9, 17, 16, 15, 14, 13, 22, 21, 20, 19, 23, 22, 21, 20, 24, 23, 22, 21, 25, 24, 23, 22, 18, 17, 16]
private def lengthBlock29 : List ℕ := [15, 19, 18, 17, 16, 20, 19, 18, 17, 21, 20, 19, 18, 8, 16, 21, 22, 23, 24, 15, 20, 21, 22, 23, 14, 19, 20, 21, 22, 13, 18, 19]
private def lengthBlock30 : List ℕ := [20, 21, 12, 21, 20, 19, 18, 22, 21, 20, 19, 23, 22, 21, 20, 24, 23, 22, 21, 17, 16, 15, 14, 13, 18, 17, 16, 15, 14, 19, 18, 17]
private def lengthBlock31 : List ℕ := [16, 15, 20, 19, 18, 17, 16, 14, 18, 22, 13, 17, 21, 12, 16, 20, 11, 15, 19, 10, 18, 17, 16, 15, 14, 22, 21, 20, 19, 15, 19, 23]
private def lengthBlock32 : List ℕ := [14, 18, 22, 13, 17, 21, 12, 16, 20, 11, 19, 18, 17, 16, 15, 23, 22, 21, 20, 16, 20, 24, 15, 19, 23, 14, 18, 22, 13, 17, 21, 12]
private def lengthBlock33 : List ℕ := [20, 19, 18, 17, 16, 24, 23, 22, 21, 17, 21, 25, 16, 20, 24, 15, 19, 23, 14, 18, 22, 13, 21, 20, 19, 18, 17, 25, 24, 23, 22, 18]
private def lengthBlock34 : List ℕ := [22, 23, 24, 25, 17, 15, 19, 20, 21, 22, 17, 16, 21, 22, 23, 24, 14, 19, 20, 21, 22, 12, 22, 20, 21, 19, 17, 22, 19, 21, 18, 16]
private def lengthBlock35 : List ℕ := [23, 21, 22, 20, 18, 23, 20, 22, 19, 17, 24, 22, 23, 21, 19, 24, 21, 23, 20, 18, 25, 23, 24, 22, 20, 25, 22, 24, 21, 19, 17, 21]
private def lengthBlock36 : List ℕ := [22, 23, 24, 16, 14, 18, 19, 20, 21, 16, 15, 20, 21, 22, 23, 13, 18, 19, 20, 21, 11, 21, 19, 20, 18, 16, 21, 18, 20, 17, 15, 22]
private def lengthBlock37 : List ℕ := [20, 21, 19, 17, 22, 19, 21, 18, 16, 23, 21, 22, 20, 18, 23, 20, 22, 19, 17, 24, 22, 23, 21, 19, 24, 21, 23, 20, 18, 16, 20, 21]
private def lengthBlock38 : List ℕ := [22, 23, 15, 13, 17, 18, 19, 20, 15, 14, 19, 20, 21, 22, 12, 17, 18, 19, 20, 10, 20, 18, 19, 17, 15, 20, 17, 19, 16, 14, 21, 19]
private def lengthBlock39 : List ℕ := [20, 18, 16, 21, 18, 20, 17, 15, 22, 20, 21, 19, 17, 22, 19, 21, 18, 16, 23, 21, 22, 20, 18, 23, 20, 22, 19, 17, 15, 19, 20, 21]
private def lengthBlock40 : List ℕ := [22, 14, 12, 16, 17, 18, 19, 14, 13, 18, 19, 20, 21, 11, 16, 17, 18, 19, 9, 19, 17, 18, 16, 14, 19, 16, 18, 15, 13, 20, 18, 19]
private def lengthBlock41 : List ℕ := [17, 15, 20, 17, 19, 16, 14, 21, 19, 20, 18, 16, 21, 18, 20, 17, 15, 22, 20, 21, 19, 17, 22, 19, 21, 18, 16, 15, 19, 20, 21, 22]
private def lengthBlock42 : List ℕ := [14, 18, 19, 20, 21, 13, 17, 18, 19, 20, 12, 16, 17, 18, 19, 18, 22, 23, 24, 25, 17, 21, 22, 23, 24, 16, 20, 21, 22, 23, 15, 19]
private def lengthBlock43 : List ℕ := [20, 21, 22, 13, 22, 21, 20, 19, 23, 22, 21, 20, 24, 23, 22, 21, 25, 24, 23, 22, 11, 20, 19, 18, 17, 15, 21, 20, 19, 18, 16, 22]
private def lengthBlock44 : List ℕ := [21, 20, 19, 17, 23, 22, 21, 20, 18, 17, 16, 15, 14, 12, 21, 20, 19, 18, 22, 21, 20, 19, 23, 22, 21, 20, 24, 23, 22, 21, 10, 19]
private def lengthBlock45 : List ℕ := [18, 17, 16, 20, 19, 18, 17, 21, 20, 19, 18, 22, 21, 20, 19, 12, 11, 21, 19, 17, 20, 18, 16, 19, 17, 15, 18, 16, 14, 19, 18, 17]
private def lengthBlock46 : List ℕ := [16, 21, 20, 19, 18, 14, 12, 22, 20, 18, 21, 19, 17, 20, 18, 16, 19, 17, 15, 20, 19, 18, 17, 22, 21, 20, 19, 15, 13, 23, 21, 19]
private def lengthBlock47 : List ℕ := [22, 20, 18, 21, 19, 17, 20, 18, 16, 21, 20, 19, 18, 23, 22, 21, 20, 16, 14, 24, 22, 20, 23, 21, 19, 22, 20, 18, 21, 19, 17, 22]
private def lengthBlock48 : List ℕ := [21, 20, 19, 24, 23, 22, 21, 17, 15, 14, 19, 20, 21, 22, 13, 18, 19, 20, 21, 12, 17, 18, 19, 20, 11, 16, 17, 18, 19, 17, 16, 15]
private def lengthBlock49 : List ℕ := [14, 13, 22, 21, 20, 19, 23, 22, 21, 20, 24, 23, 22, 21, 25, 24, 23, 22, 10, 19, 18, 17, 16, 20, 19, 18, 17, 21, 20, 19, 18, 22]
private def lengthBlock50 : List ℕ := [21, 20, 19, 16, 21, 22, 23, 24, 15, 20, 21, 22, 23, 14, 19, 20, 21, 22, 13, 18, 19, 20, 21, 12, 21, 20, 19, 18, 22, 21, 20, 19]
private def lengthBlock51 : List ℕ := [23, 22, 21, 20, 24, 23, 22, 21, 9, 18, 17, 16, 15, 14, 19, 18, 17, 16, 15, 20, 19, 18, 17, 16, 21, 20, 19, 18, 17, 11, 10, 22]
private def lengthBlock52 : List ℕ := [19, 16, 21, 18, 15, 20, 17, 14, 19, 16, 13, 19, 18, 17, 16, 22, 21, 20, 19, 15, 12, 23, 20, 17, 22, 19, 16, 21, 18, 15, 20, 17]
private def lengthBlock53 : List ℕ := [14, 20, 19, 18, 17, 23, 22, 21, 20, 16, 13, 24, 21, 18, 23, 20, 17, 22, 19, 16, 21, 18, 15, 21, 20, 19, 18, 24, 23, 22, 21, 17]
private def lengthBlock54 : List ℕ := [14, 25, 22, 19, 24, 21, 18, 23, 20, 17, 22, 19, 16, 22, 21, 20, 19, 25, 24, 23, 22, 18, 15, 15, 18, 22, 23, 24, 25, 19, 20, 21]

def lengthAt (i : ℕ) : ℕ :=
  let j := min i (flipRank i)
  if j < 864 then
    if j < 416 then
      if j < 192 then
        if j < 96 then
          if j < 32 then
            (lengthBlock0).getD (j - 0) 0
          else
            if j < 64 then
              (lengthBlock1).getD (j - 32) 0
            else
              (lengthBlock2).getD (j - 64) 0
        else
          if j < 128 then
            (lengthBlock3).getD (j - 96) 0
          else
            if j < 160 then
              (lengthBlock4).getD (j - 128) 0
            else
              (lengthBlock5).getD (j - 160) 0
      else
        if j < 288 then
          if j < 224 then
            (lengthBlock6).getD (j - 192) 0
          else
            if j < 256 then
              (lengthBlock7).getD (j - 224) 0
            else
              (lengthBlock8).getD (j - 256) 0
        else
          if j < 352 then
            if j < 320 then
              (lengthBlock9).getD (j - 288) 0
            else
              (lengthBlock10).getD (j - 320) 0
          else
            if j < 384 then
              (lengthBlock11).getD (j - 352) 0
            else
              (lengthBlock12).getD (j - 384) 0
    else
      if j < 640 then
        if j < 512 then
          if j < 448 then
            (lengthBlock13).getD (j - 416) 0
          else
            if j < 480 then
              (lengthBlock14).getD (j - 448) 0
            else
              (lengthBlock15).getD (j - 480) 0
        else
          if j < 576 then
            if j < 544 then
              (lengthBlock16).getD (j - 512) 0
            else
              (lengthBlock17).getD (j - 544) 0
          else
            if j < 608 then
              (lengthBlock18).getD (j - 576) 0
            else
              (lengthBlock19).getD (j - 608) 0
      else
        if j < 736 then
          if j < 672 then
            (lengthBlock20).getD (j - 640) 0
          else
            if j < 704 then
              (lengthBlock21).getD (j - 672) 0
            else
              (lengthBlock22).getD (j - 704) 0
        else
          if j < 800 then
            if j < 768 then
              (lengthBlock23).getD (j - 736) 0
            else
              (lengthBlock24).getD (j - 768) 0
          else
            if j < 832 then
              (lengthBlock25).getD (j - 800) 0
            else
              (lengthBlock26).getD (j - 832) 0
  else
    if j < 1312 then
      if j < 1088 then
        if j < 960 then
          if j < 896 then
            (lengthBlock27).getD (j - 864) 0
          else
            if j < 928 then
              (lengthBlock28).getD (j - 896) 0
            else
              (lengthBlock29).getD (j - 928) 0
        else
          if j < 1024 then
            if j < 992 then
              (lengthBlock30).getD (j - 960) 0
            else
              (lengthBlock31).getD (j - 992) 0
          else
            if j < 1056 then
              (lengthBlock32).getD (j - 1024) 0
            else
              (lengthBlock33).getD (j - 1056) 0
      else
        if j < 1184 then
          if j < 1120 then
            (lengthBlock34).getD (j - 1088) 0
          else
            if j < 1152 then
              (lengthBlock35).getD (j - 1120) 0
            else
              (lengthBlock36).getD (j - 1152) 0
        else
          if j < 1248 then
            if j < 1216 then
              (lengthBlock37).getD (j - 1184) 0
            else
              (lengthBlock38).getD (j - 1216) 0
          else
            if j < 1280 then
              (lengthBlock39).getD (j - 1248) 0
            else
              (lengthBlock40).getD (j - 1280) 0
    else
      if j < 1536 then
        if j < 1408 then
          if j < 1344 then
            (lengthBlock41).getD (j - 1312) 0
          else
            if j < 1376 then
              (lengthBlock42).getD (j - 1344) 0
            else
              (lengthBlock43).getD (j - 1376) 0
        else
          if j < 1472 then
            if j < 1440 then
              (lengthBlock44).getD (j - 1408) 0
            else
              (lengthBlock45).getD (j - 1440) 0
          else
            if j < 1504 then
              (lengthBlock46).getD (j - 1472) 0
            else
              (lengthBlock47).getD (j - 1504) 0
      else
        if j < 1632 then
          if j < 1568 then
            (lengthBlock48).getD (j - 1536) 0
          else
            if j < 1600 then
              (lengthBlock49).getD (j - 1568) 0
            else
              (lengthBlock50).getD (j - 1600) 0
        else
          if j < 1696 then
            if j < 1664 then
              (lengthBlock51).getD (j - 1632) 0
            else
              (lengthBlock52).getD (j - 1664) 0
          else
            if j < 1728 then
              (lengthBlock53).getD (j - 1696) 0
            else
              (lengthBlock54).getD (j - 1728) 0

theorem lengths_by_rank : lenList = (List.range 3502).map lengthAt := by decide +kernel

theorem lengthAt_ok (i : ℕ) (hi : i < 3502) : (dict.lab i).length = lengthAt i := by
  rw [← len_ok i hi, lengths_by_rank, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [List.getElem?_eq_getElem (show i < (List.range 3502).length by simpa using hi)]

theorem lengthAt_flip (i : ℕ) (hi : i < 3502) : lengthAt (flipRank i) = lengthAt i := by
  simp only [lengthAt, flipRank_twice i hi, Nat.min_comm (flipRank i) i]

theorem capAt_flip (i : ℕ) (hi : i < 3502) : capAt (flipRank i) = capAt i := by
  have hc : ∀ j ∈ List.range 3502, capAt (flipRank j) = capAt j := by decide +kernel
  exact hc i (List.mem_range.mpr hi)

end Zimin.F42.BlockCatalogue.FastCover
