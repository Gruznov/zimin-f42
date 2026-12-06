import Zimin.Data.Full.B015
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r061440 := (B015.c0480.take 6).map toRow

def r061446 := (B015.c0480.drop 6).map toRow

private theorem chunk0480_rows : B015.c0480.map toRow = r061440 ++ r061446 := rfl

def r061568 := B015.c0481.map toRow

private theorem chunk0481_rows : B015.c0481.map toRow = r061568 := rfl

def r061696 := (B015.c0482.take 6).map toRow

def r061702 := (B015.c0482.drop 6).map toRow

private theorem chunk0482_rows : B015.c0482.map toRow = r061696 ++ r061702 := rfl

def r061824 := B015.c0483.map toRow

private theorem chunk0483_rows : B015.c0483.map toRow = r061824 := rfl

def r061952 := (B015.c0484.take 6).map toRow

def r061958 := (B015.c0484.drop 6).map toRow

private theorem chunk0484_rows : B015.c0484.map toRow = r061952 ++ r061958 := rfl

def r062080 := B015.c0485.map toRow

private theorem chunk0485_rows : B015.c0485.map toRow = r062080 := rfl

def r062208 := (B015.c0486.take 6).map toRow

def r062214 := (B015.c0486.drop 6).map toRow

private theorem chunk0486_rows : B015.c0486.map toRow = r062208 ++ r062214 := rfl

def r062336 := B015.c0487.map toRow

private theorem chunk0487_rows : B015.c0487.map toRow = r062336 := rfl

def r062464 := (B015.c0488.take 6).map toRow

def r062470 := (B015.c0488.drop 6).map toRow

private theorem chunk0488_rows : B015.c0488.map toRow = r062464 ++ r062470 := rfl

def r062592 := B015.c0489.map toRow

private theorem chunk0489_rows : B015.c0489.map toRow = r062592 := rfl

def r062720 := (B015.c0490.take 6).map toRow

def r062726 := (B015.c0490.drop 6).map toRow

private theorem chunk0490_rows : B015.c0490.map toRow = r062720 ++ r062726 := rfl

def r062848 := B015.c0491.map toRow

private theorem chunk0491_rows : B015.c0491.map toRow = r062848 := rfl

def r062976 := (B015.c0492.take 6).map toRow

def r062982 := (B015.c0492.drop 6).map toRow

private theorem chunk0492_rows : B015.c0492.map toRow = r062976 ++ r062982 := rfl

def r063104 := B015.c0493.map toRow

private theorem chunk0493_rows : B015.c0493.map toRow = r063104 := rfl

def r063232 := (B015.c0494.take 6).map toRow

def r063238 := (B015.c0494.drop 6).map toRow

private theorem chunk0494_rows : B015.c0494.map toRow = r063232 ++ r063238 := rfl

def r063360 := B015.c0495.map toRow

private theorem chunk0495_rows : B015.c0495.map toRow = r063360 := rfl

def r063488 := (B015.c0496.take 6).map toRow

def r063494 := (B015.c0496.drop 6).map toRow

private theorem chunk0496_rows : B015.c0496.map toRow = r063488 ++ r063494 := rfl

def r063616 := B015.c0497.map toRow

private theorem chunk0497_rows : B015.c0497.map toRow = r063616 := rfl

def r063744 := (B015.c0498.take 6).map toRow

def r063750 := (B015.c0498.drop 6).map toRow

private theorem chunk0498_rows : B015.c0498.map toRow = r063744 ++ r063750 := rfl

def r063872 := B015.c0499.map toRow

private theorem chunk0499_rows : B015.c0499.map toRow = r063872 := rfl

def r064000 := (B015.c0500.take 6).map toRow

def r064006 := (B015.c0500.drop 6).map toRow

private theorem chunk0500_rows : B015.c0500.map toRow = r064000 ++ r064006 := rfl

def r064128 := B015.c0501.map toRow

private theorem chunk0501_rows : B015.c0501.map toRow = r064128 := rfl

def r064256 := (B015.c0502.take 6).map toRow

def r064262 := (B015.c0502.drop 6).map toRow

private theorem chunk0502_rows : B015.c0502.map toRow = r064256 ++ r064262 := rfl

def r064384 := B015.c0503.map toRow

private theorem chunk0503_rows : B015.c0503.map toRow = r064384 := rfl

def r064512 := (B015.c0504.take 6).map toRow

def r064518 := (B015.c0504.drop 6).map toRow

private theorem chunk0504_rows : B015.c0504.map toRow = r064512 ++ r064518 := rfl

def r064640 := B015.c0505.map toRow

private theorem chunk0505_rows : B015.c0505.map toRow = r064640 := rfl

def r064768 := (B015.c0506.take 6).map toRow

def r064774 := (B015.c0506.drop 6).map toRow

private theorem chunk0506_rows : B015.c0506.map toRow = r064768 ++ r064774 := rfl

def r064896 := B015.c0507.map toRow

private theorem chunk0507_rows : B015.c0507.map toRow = r064896 := rfl

def r065024 := (B015.c0508.take 6).map toRow

def r065030 := (B015.c0508.drop 6).map toRow

private theorem chunk0508_rows : B015.c0508.map toRow = r065024 ++ r065030 := rfl

def r065152 := B015.c0509.map toRow

private theorem chunk0509_rows : B015.c0509.map toRow = r065152 := rfl

def r065280 := (B015.c0510.take 6).map toRow

def r065286 := (B015.c0510.drop 6).map toRow

private theorem chunk0510_rows : B015.c0510.map toRow = r065280 ++ r065286 := rfl

def r065408 := B015.c0511.map toRow

private theorem chunk0511_rows : B015.c0511.map toRow = r065408 := rfl

def seg061440 := r061440 ++ r061446 ++ r061568 ++ r061696 ++ r061702 ++ r061824 ++ r061952 ++ r061958 ++ r062080 ++ r062208 ++ r062214 ++ r062336 ++ r062464 ++ r062470 ++ r062592 ++ r062720 ++ r062726 ++ r062848 ++ r062976 ++ r062982 ++ r063104 ++ r063232 ++ r063238 ++ r063360 ++ r063488 ++ r063494 ++ r063616 ++ r063744 ++ r063750 ++ r063872 ++ r064000

def seg064006 := r064006 ++ r064128 ++ r064256 ++ r064262 ++ r064384 ++ r064512 ++ r064518 ++ r064640 ++ r064768 ++ r064774 ++ r064896 ++ r065024 ++ r065030 ++ r065152 ++ r065280 ++ r065286 ++ r065408

theorem page15_rows : B015.arcs.map toRow = seg061440 ++ seg064006 := by
  simp only [B015.arcs, List.map_append, chunk0480_rows, chunk0481_rows, chunk0482_rows, chunk0483_rows, chunk0484_rows, chunk0485_rows, chunk0486_rows, chunk0487_rows, chunk0488_rows, chunk0489_rows, chunk0490_rows, chunk0491_rows, chunk0492_rows, chunk0493_rows, chunk0494_rows, chunk0495_rows, chunk0496_rows, chunk0497_rows, chunk0498_rows, chunk0499_rows, chunk0500_rows, chunk0501_rows, chunk0502_rows, chunk0503_rows, chunk0504_rows, chunk0505_rows, chunk0506_rows, chunk0507_rows, chunk0508_rows, chunk0509_rows, chunk0510_rows, chunk0511_rows, seg061440, seg064006, List.append_assoc]

end Zimin.F42.LabelGraph
