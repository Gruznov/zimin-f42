import Zimin.Data.Full.B031
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r126976 := (B031.c0992.take 6).map toRow

def r126982 := (B031.c0992.drop 6).map toRow

private theorem chunk0992_rows : B031.c0992.map toRow = r126976 ++ r126982 := rfl

def r127104 := B031.c0993.map toRow

private theorem chunk0993_rows : B031.c0993.map toRow = r127104 := rfl

def r127232 := (B031.c0994.take 6).map toRow

def r127238 := (B031.c0994.drop 6).map toRow

private theorem chunk0994_rows : B031.c0994.map toRow = r127232 ++ r127238 := rfl

def r127360 := B031.c0995.map toRow

private theorem chunk0995_rows : B031.c0995.map toRow = r127360 := rfl

def r127488 := (B031.c0996.take 6).map toRow

def r127494 := (B031.c0996.drop 6).map toRow

private theorem chunk0996_rows : B031.c0996.map toRow = r127488 ++ r127494 := rfl

def r127616 := B031.c0997.map toRow

private theorem chunk0997_rows : B031.c0997.map toRow = r127616 := rfl

def r127744 := (B031.c0998.take 6).map toRow

def r127750 := (B031.c0998.drop 6).map toRow

private theorem chunk0998_rows : B031.c0998.map toRow = r127744 ++ r127750 := rfl

def r127872 := B031.c0999.map toRow

private theorem chunk0999_rows : B031.c0999.map toRow = r127872 := rfl

def r128000 := (B031.c1000.take 6).map toRow

def r128006 := (B031.c1000.drop 6).map toRow

private theorem chunk1000_rows : B031.c1000.map toRow = r128000 ++ r128006 := rfl

def r128128 := B031.c1001.map toRow

private theorem chunk1001_rows : B031.c1001.map toRow = r128128 := rfl

def r128256 := (B031.c1002.take 6).map toRow

def r128262 := (B031.c1002.drop 6).map toRow

private theorem chunk1002_rows : B031.c1002.map toRow = r128256 ++ r128262 := rfl

def r128384 := B031.c1003.map toRow

private theorem chunk1003_rows : B031.c1003.map toRow = r128384 := rfl

def r128512 := (B031.c1004.take 6).map toRow

def r128518 := (B031.c1004.drop 6).map toRow

private theorem chunk1004_rows : B031.c1004.map toRow = r128512 ++ r128518 := rfl

def r128640 := B031.c1005.map toRow

private theorem chunk1005_rows : B031.c1005.map toRow = r128640 := rfl

def r128768 := (B031.c1006.take 6).map toRow

def r128774 := (B031.c1006.drop 6).map toRow

private theorem chunk1006_rows : B031.c1006.map toRow = r128768 ++ r128774 := rfl

def r128896 := B031.c1007.map toRow

private theorem chunk1007_rows : B031.c1007.map toRow = r128896 := rfl

def r129024 := (B031.c1008.take 6).map toRow

def r129030 := (B031.c1008.drop 6).map toRow

private theorem chunk1008_rows : B031.c1008.map toRow = r129024 ++ r129030 := rfl

def r129152 := B031.c1009.map toRow

private theorem chunk1009_rows : B031.c1009.map toRow = r129152 := rfl

def r129280 := (B031.c1010.take 6).map toRow

def r129286 := (B031.c1010.drop 6).map toRow

private theorem chunk1010_rows : B031.c1010.map toRow = r129280 ++ r129286 := rfl

def r129408 := B031.c1011.map toRow

private theorem chunk1011_rows : B031.c1011.map toRow = r129408 := rfl

def r129536 := (B031.c1012.take 6).map toRow

def r129542 := (B031.c1012.drop 6).map toRow

private theorem chunk1012_rows : B031.c1012.map toRow = r129536 ++ r129542 := rfl

def r129664 := B031.c1013.map toRow

private theorem chunk1013_rows : B031.c1013.map toRow = r129664 := rfl

def r129792 := (B031.c1014.take 6).map toRow

def r129798 := (B031.c1014.drop 6).map toRow

private theorem chunk1014_rows : B031.c1014.map toRow = r129792 ++ r129798 := rfl

def r129920 := B031.c1015.map toRow

private theorem chunk1015_rows : B031.c1015.map toRow = r129920 := rfl

def r130048 := (B031.c1016.take 6).map toRow

def r130054 := (B031.c1016.drop 6).map toRow

private theorem chunk1016_rows : B031.c1016.map toRow = r130048 ++ r130054 := rfl

def r130176 := B031.c1017.map toRow

private theorem chunk1017_rows : B031.c1017.map toRow = r130176 := rfl

def r130304 := (B031.c1018.take 6).map toRow

def r130310 := (B031.c1018.drop 6).map toRow

private theorem chunk1018_rows : B031.c1018.map toRow = r130304 ++ r130310 := rfl

def r130432 := B031.c1019.map toRow

private theorem chunk1019_rows : B031.c1019.map toRow = r130432 := rfl

def r130560 := (B031.c1020.take 6).map toRow

def r130566 := (B031.c1020.drop 6).map toRow

private theorem chunk1020_rows : B031.c1020.map toRow = r130560 ++ r130566 := rfl

def r130688 := B031.c1021.map toRow

private theorem chunk1021_rows : B031.c1021.map toRow = r130688 := rfl

def r130816 := (B031.c1022.take 6).map toRow

def r130822 := (B031.c1022.drop 6).map toRow

private theorem chunk1022_rows : B031.c1022.map toRow = r130816 ++ r130822 := rfl

def r130944 := B031.c1023.map toRow

private theorem chunk1023_rows : B031.c1023.map toRow = r130944 := rfl

def seg126976 := r126976 ++ r126982 ++ r127104 ++ r127232 ++ r127238 ++ r127360 ++ r127488 ++ r127494 ++ r127616 ++ r127744 ++ r127750 ++ r127872 ++ r128000 ++ r128006 ++ r128128 ++ r128256 ++ r128262 ++ r128384 ++ r128512 ++ r128518 ++ r128640 ++ r128768 ++ r128774 ++ r128896 ++ r129024 ++ r129030 ++ r129152 ++ r129280 ++ r129286 ++ r129408 ++ r129536

def seg129542 := r129542 ++ r129664 ++ r129792 ++ r129798 ++ r129920 ++ r130048 ++ r130054 ++ r130176 ++ r130304 ++ r130310 ++ r130432 ++ r130560 ++ r130566 ++ r130688 ++ r130816 ++ r130822 ++ r130944

theorem page31_rows : B031.arcs.map toRow = seg126976 ++ seg129542 := by
  simp only [B031.arcs, List.map_append, chunk0992_rows, chunk0993_rows, chunk0994_rows, chunk0995_rows, chunk0996_rows, chunk0997_rows, chunk0998_rows, chunk0999_rows, chunk1000_rows, chunk1001_rows, chunk1002_rows, chunk1003_rows, chunk1004_rows, chunk1005_rows, chunk1006_rows, chunk1007_rows, chunk1008_rows, chunk1009_rows, chunk1010_rows, chunk1011_rows, chunk1012_rows, chunk1013_rows, chunk1014_rows, chunk1015_rows, chunk1016_rows, chunk1017_rows, chunk1018_rows, chunk1019_rows, chunk1020_rows, chunk1021_rows, chunk1022_rows, chunk1023_rows, seg126976, seg129542, List.append_assoc]

end Zimin.F42.LabelGraph
