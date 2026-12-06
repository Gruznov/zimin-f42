import Zimin.Data.Full.B017
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r069632 := (B017.c0544.take 6).map toRow

def r069638 := (B017.c0544.drop 6).map toRow

private theorem chunk0544_rows : B017.c0544.map toRow = r069632 ++ r069638 := rfl

def r069760 := B017.c0545.map toRow

private theorem chunk0545_rows : B017.c0545.map toRow = r069760 := rfl

def r069888 := (B017.c0546.take 6).map toRow

def r069894 := (B017.c0546.drop 6).map toRow

private theorem chunk0546_rows : B017.c0546.map toRow = r069888 ++ r069894 := rfl

def r070016 := B017.c0547.map toRow

private theorem chunk0547_rows : B017.c0547.map toRow = r070016 := rfl

def r070144 := (B017.c0548.take 6).map toRow

def r070150 := (B017.c0548.drop 6).map toRow

private theorem chunk0548_rows : B017.c0548.map toRow = r070144 ++ r070150 := rfl

def r070272 := B017.c0549.map toRow

private theorem chunk0549_rows : B017.c0549.map toRow = r070272 := rfl

def r070400 := (B017.c0550.take 6).map toRow

def r070406 := (B017.c0550.drop 6).map toRow

private theorem chunk0550_rows : B017.c0550.map toRow = r070400 ++ r070406 := rfl

def r070528 := B017.c0551.map toRow

private theorem chunk0551_rows : B017.c0551.map toRow = r070528 := rfl

def r070656 := (B017.c0552.take 6).map toRow

def r070662 := (B017.c0552.drop 6).map toRow

private theorem chunk0552_rows : B017.c0552.map toRow = r070656 ++ r070662 := rfl

def r070784 := B017.c0553.map toRow

private theorem chunk0553_rows : B017.c0553.map toRow = r070784 := rfl

def r070912 := (B017.c0554.take 6).map toRow

def r070918 := (B017.c0554.drop 6).map toRow

private theorem chunk0554_rows : B017.c0554.map toRow = r070912 ++ r070918 := rfl

def r071040 := B017.c0555.map toRow

private theorem chunk0555_rows : B017.c0555.map toRow = r071040 := rfl

def r071168 := (B017.c0556.take 6).map toRow

def r071174 := (B017.c0556.drop 6).map toRow

private theorem chunk0556_rows : B017.c0556.map toRow = r071168 ++ r071174 := rfl

def r071296 := B017.c0557.map toRow

private theorem chunk0557_rows : B017.c0557.map toRow = r071296 := rfl

def r071424 := (B017.c0558.take 6).map toRow

def r071430 := (B017.c0558.drop 6).map toRow

private theorem chunk0558_rows : B017.c0558.map toRow = r071424 ++ r071430 := rfl

def r071552 := B017.c0559.map toRow

private theorem chunk0559_rows : B017.c0559.map toRow = r071552 := rfl

def r071680 := (B017.c0560.take 6).map toRow

def r071686 := (B017.c0560.drop 6).map toRow

private theorem chunk0560_rows : B017.c0560.map toRow = r071680 ++ r071686 := rfl

def r071808 := B017.c0561.map toRow

private theorem chunk0561_rows : B017.c0561.map toRow = r071808 := rfl

def r071936 := (B017.c0562.take 6).map toRow

def r071942 := (B017.c0562.drop 6).map toRow

private theorem chunk0562_rows : B017.c0562.map toRow = r071936 ++ r071942 := rfl

def r072064 := B017.c0563.map toRow

private theorem chunk0563_rows : B017.c0563.map toRow = r072064 := rfl

def r072192 := (B017.c0564.take 6).map toRow

def r072198 := (B017.c0564.drop 6).map toRow

private theorem chunk0564_rows : B017.c0564.map toRow = r072192 ++ r072198 := rfl

def r072320 := B017.c0565.map toRow

private theorem chunk0565_rows : B017.c0565.map toRow = r072320 := rfl

def r072448 := (B017.c0566.take 6).map toRow

def r072454 := (B017.c0566.drop 6).map toRow

private theorem chunk0566_rows : B017.c0566.map toRow = r072448 ++ r072454 := rfl

def r072576 := B017.c0567.map toRow

private theorem chunk0567_rows : B017.c0567.map toRow = r072576 := rfl

def r072704 := (B017.c0568.take 6).map toRow

def r072710 := (B017.c0568.drop 6).map toRow

private theorem chunk0568_rows : B017.c0568.map toRow = r072704 ++ r072710 := rfl

def r072832 := B017.c0569.map toRow

private theorem chunk0569_rows : B017.c0569.map toRow = r072832 := rfl

def r072960 := (B017.c0570.take 6).map toRow

def r072966 := (B017.c0570.drop 6).map toRow

private theorem chunk0570_rows : B017.c0570.map toRow = r072960 ++ r072966 := rfl

def r073088 := B017.c0571.map toRow

private theorem chunk0571_rows : B017.c0571.map toRow = r073088 := rfl

def r073216 := (B017.c0572.take 6).map toRow

def r073222 := (B017.c0572.drop 6).map toRow

private theorem chunk0572_rows : B017.c0572.map toRow = r073216 ++ r073222 := rfl

def r073344 := B017.c0573.map toRow

private theorem chunk0573_rows : B017.c0573.map toRow = r073344 := rfl

def r073472 := (B017.c0574.take 6).map toRow

def r073478 := (B017.c0574.drop 6).map toRow

private theorem chunk0574_rows : B017.c0574.map toRow = r073472 ++ r073478 := rfl

def r073600 := B017.c0575.map toRow

private theorem chunk0575_rows : B017.c0575.map toRow = r073600 := rfl

def seg069632 := r069632 ++ r069638 ++ r069760 ++ r069888 ++ r069894 ++ r070016 ++ r070144 ++ r070150 ++ r070272 ++ r070400 ++ r070406 ++ r070528 ++ r070656 ++ r070662 ++ r070784 ++ r070912 ++ r070918 ++ r071040 ++ r071168 ++ r071174 ++ r071296 ++ r071424 ++ r071430 ++ r071552 ++ r071680 ++ r071686 ++ r071808 ++ r071936 ++ r071942 ++ r072064 ++ r072192

def seg072198 := r072198 ++ r072320 ++ r072448 ++ r072454 ++ r072576 ++ r072704 ++ r072710 ++ r072832 ++ r072960 ++ r072966 ++ r073088 ++ r073216 ++ r073222 ++ r073344 ++ r073472 ++ r073478 ++ r073600

theorem page17_rows : B017.arcs.map toRow = seg069632 ++ seg072198 := by
  simp only [B017.arcs, List.map_append, chunk0544_rows, chunk0545_rows, chunk0546_rows, chunk0547_rows, chunk0548_rows, chunk0549_rows, chunk0550_rows, chunk0551_rows, chunk0552_rows, chunk0553_rows, chunk0554_rows, chunk0555_rows, chunk0556_rows, chunk0557_rows, chunk0558_rows, chunk0559_rows, chunk0560_rows, chunk0561_rows, chunk0562_rows, chunk0563_rows, chunk0564_rows, chunk0565_rows, chunk0566_rows, chunk0567_rows, chunk0568_rows, chunk0569_rows, chunk0570_rows, chunk0571_rows, chunk0572_rows, chunk0573_rows, chunk0574_rows, chunk0575_rows, seg069632, seg072198, List.append_assoc]

end Zimin.F42.LabelGraph
