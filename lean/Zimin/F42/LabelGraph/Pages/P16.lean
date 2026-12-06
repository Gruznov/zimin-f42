import Zimin.Data.Full.B016
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r065536 := (B016.c0512.take 6).map toRow

def r065542 := (B016.c0512.drop 6).map toRow

private theorem chunk0512_rows : B016.c0512.map toRow = r065536 ++ r065542 := rfl

def r065664 := B016.c0513.map toRow

private theorem chunk0513_rows : B016.c0513.map toRow = r065664 := rfl

def r065792 := (B016.c0514.take 6).map toRow

def r065798 := (B016.c0514.drop 6).map toRow

private theorem chunk0514_rows : B016.c0514.map toRow = r065792 ++ r065798 := rfl

def r065920 := B016.c0515.map toRow

private theorem chunk0515_rows : B016.c0515.map toRow = r065920 := rfl

def r066048 := (B016.c0516.take 6).map toRow

def r066054 := (B016.c0516.drop 6).map toRow

private theorem chunk0516_rows : B016.c0516.map toRow = r066048 ++ r066054 := rfl

def r066176 := B016.c0517.map toRow

private theorem chunk0517_rows : B016.c0517.map toRow = r066176 := rfl

def r066304 := (B016.c0518.take 6).map toRow

def r066310 := (B016.c0518.drop 6).map toRow

private theorem chunk0518_rows : B016.c0518.map toRow = r066304 ++ r066310 := rfl

def r066432 := B016.c0519.map toRow

private theorem chunk0519_rows : B016.c0519.map toRow = r066432 := rfl

def r066560 := (B016.c0520.take 6).map toRow

def r066566 := (B016.c0520.drop 6).map toRow

private theorem chunk0520_rows : B016.c0520.map toRow = r066560 ++ r066566 := rfl

def r066688 := B016.c0521.map toRow

private theorem chunk0521_rows : B016.c0521.map toRow = r066688 := rfl

def r066816 := (B016.c0522.take 6).map toRow

def r066822 := (B016.c0522.drop 6).map toRow

private theorem chunk0522_rows : B016.c0522.map toRow = r066816 ++ r066822 := rfl

def r066944 := B016.c0523.map toRow

private theorem chunk0523_rows : B016.c0523.map toRow = r066944 := rfl

def r067072 := (B016.c0524.take 6).map toRow

def r067078 := (B016.c0524.drop 6).map toRow

private theorem chunk0524_rows : B016.c0524.map toRow = r067072 ++ r067078 := rfl

def r067200 := B016.c0525.map toRow

private theorem chunk0525_rows : B016.c0525.map toRow = r067200 := rfl

def r067328 := (B016.c0526.take 6).map toRow

def r067334 := (B016.c0526.drop 6).map toRow

private theorem chunk0526_rows : B016.c0526.map toRow = r067328 ++ r067334 := rfl

def r067456 := B016.c0527.map toRow

private theorem chunk0527_rows : B016.c0527.map toRow = r067456 := rfl

def r067584 := (B016.c0528.take 6).map toRow

def r067590 := (B016.c0528.drop 6).map toRow

private theorem chunk0528_rows : B016.c0528.map toRow = r067584 ++ r067590 := rfl

def r067712 := B016.c0529.map toRow

private theorem chunk0529_rows : B016.c0529.map toRow = r067712 := rfl

def r067840 := (B016.c0530.take 6).map toRow

def r067846 := (B016.c0530.drop 6).map toRow

private theorem chunk0530_rows : B016.c0530.map toRow = r067840 ++ r067846 := rfl

def r067968 := B016.c0531.map toRow

private theorem chunk0531_rows : B016.c0531.map toRow = r067968 := rfl

def r068096 := (B016.c0532.take 6).map toRow

def r068102 := (B016.c0532.drop 6).map toRow

private theorem chunk0532_rows : B016.c0532.map toRow = r068096 ++ r068102 := rfl

def r068224 := B016.c0533.map toRow

private theorem chunk0533_rows : B016.c0533.map toRow = r068224 := rfl

def r068352 := (B016.c0534.take 6).map toRow

def r068358 := (B016.c0534.drop 6).map toRow

private theorem chunk0534_rows : B016.c0534.map toRow = r068352 ++ r068358 := rfl

def r068480 := B016.c0535.map toRow

private theorem chunk0535_rows : B016.c0535.map toRow = r068480 := rfl

def r068608 := (B016.c0536.take 6).map toRow

def r068614 := (B016.c0536.drop 6).map toRow

private theorem chunk0536_rows : B016.c0536.map toRow = r068608 ++ r068614 := rfl

def r068736 := B016.c0537.map toRow

private theorem chunk0537_rows : B016.c0537.map toRow = r068736 := rfl

def r068864 := (B016.c0538.take 6).map toRow

def r068870 := (B016.c0538.drop 6).map toRow

private theorem chunk0538_rows : B016.c0538.map toRow = r068864 ++ r068870 := rfl

def r068992 := B016.c0539.map toRow

private theorem chunk0539_rows : B016.c0539.map toRow = r068992 := rfl

def r069120 := (B016.c0540.take 6).map toRow

def r069126 := (B016.c0540.drop 6).map toRow

private theorem chunk0540_rows : B016.c0540.map toRow = r069120 ++ r069126 := rfl

def r069248 := B016.c0541.map toRow

private theorem chunk0541_rows : B016.c0541.map toRow = r069248 := rfl

def r069376 := (B016.c0542.take 6).map toRow

def r069382 := (B016.c0542.drop 6).map toRow

private theorem chunk0542_rows : B016.c0542.map toRow = r069376 ++ r069382 := rfl

def r069504 := B016.c0543.map toRow

private theorem chunk0543_rows : B016.c0543.map toRow = r069504 := rfl

def seg065536 := r065536 ++ r065542 ++ r065664 ++ r065792 ++ r065798 ++ r065920 ++ r066048 ++ r066054 ++ r066176 ++ r066304 ++ r066310 ++ r066432 ++ r066560 ++ r066566 ++ r066688 ++ r066816 ++ r066822 ++ r066944 ++ r067072 ++ r067078 ++ r067200 ++ r067328 ++ r067334 ++ r067456 ++ r067584 ++ r067590 ++ r067712 ++ r067840 ++ r067846 ++ r067968 ++ r068096

def seg068102 := r068102 ++ r068224 ++ r068352 ++ r068358 ++ r068480 ++ r068608 ++ r068614 ++ r068736 ++ r068864 ++ r068870 ++ r068992 ++ r069120 ++ r069126 ++ r069248 ++ r069376 ++ r069382 ++ r069504

theorem page16_rows : B016.arcs.map toRow = seg065536 ++ seg068102 := by
  simp only [B016.arcs, List.map_append, chunk0512_rows, chunk0513_rows, chunk0514_rows, chunk0515_rows, chunk0516_rows, chunk0517_rows, chunk0518_rows, chunk0519_rows, chunk0520_rows, chunk0521_rows, chunk0522_rows, chunk0523_rows, chunk0524_rows, chunk0525_rows, chunk0526_rows, chunk0527_rows, chunk0528_rows, chunk0529_rows, chunk0530_rows, chunk0531_rows, chunk0532_rows, chunk0533_rows, chunk0534_rows, chunk0535_rows, chunk0536_rows, chunk0537_rows, chunk0538_rows, chunk0539_rows, chunk0540_rows, chunk0541_rows, chunk0542_rows, chunk0543_rows, seg065536, seg068102, List.append_assoc]

end Zimin.F42.LabelGraph
