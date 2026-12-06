import Zimin.Data.Full.B023
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r094208 := (B023.c0736.take 6).map toRow

def r094214 := (B023.c0736.drop 6).map toRow

private theorem chunk0736_rows : B023.c0736.map toRow = r094208 ++ r094214 := rfl

def r094336 := B023.c0737.map toRow

private theorem chunk0737_rows : B023.c0737.map toRow = r094336 := rfl

def r094464 := (B023.c0738.take 6).map toRow

def r094470 := (B023.c0738.drop 6).map toRow

private theorem chunk0738_rows : B023.c0738.map toRow = r094464 ++ r094470 := rfl

def r094592 := B023.c0739.map toRow

private theorem chunk0739_rows : B023.c0739.map toRow = r094592 := rfl

def r094720 := (B023.c0740.take 6).map toRow

def r094726 := (B023.c0740.drop 6).map toRow

private theorem chunk0740_rows : B023.c0740.map toRow = r094720 ++ r094726 := rfl

def r094848 := B023.c0741.map toRow

private theorem chunk0741_rows : B023.c0741.map toRow = r094848 := rfl

def r094976 := (B023.c0742.take 6).map toRow

def r094982 := (B023.c0742.drop 6).map toRow

private theorem chunk0742_rows : B023.c0742.map toRow = r094976 ++ r094982 := rfl

def r095104 := B023.c0743.map toRow

private theorem chunk0743_rows : B023.c0743.map toRow = r095104 := rfl

def r095232 := (B023.c0744.take 6).map toRow

def r095238 := (B023.c0744.drop 6).map toRow

private theorem chunk0744_rows : B023.c0744.map toRow = r095232 ++ r095238 := rfl

def r095360 := B023.c0745.map toRow

private theorem chunk0745_rows : B023.c0745.map toRow = r095360 := rfl

def r095488 := (B023.c0746.take 6).map toRow

def r095494 := (B023.c0746.drop 6).map toRow

private theorem chunk0746_rows : B023.c0746.map toRow = r095488 ++ r095494 := rfl

def r095616 := B023.c0747.map toRow

private theorem chunk0747_rows : B023.c0747.map toRow = r095616 := rfl

def r095744 := (B023.c0748.take 6).map toRow

def r095750 := (B023.c0748.drop 6).map toRow

private theorem chunk0748_rows : B023.c0748.map toRow = r095744 ++ r095750 := rfl

def r095872 := B023.c0749.map toRow

private theorem chunk0749_rows : B023.c0749.map toRow = r095872 := rfl

def r096000 := (B023.c0750.take 6).map toRow

def r096006 := (B023.c0750.drop 6).map toRow

private theorem chunk0750_rows : B023.c0750.map toRow = r096000 ++ r096006 := rfl

def r096128 := B023.c0751.map toRow

private theorem chunk0751_rows : B023.c0751.map toRow = r096128 := rfl

def r096256 := (B023.c0752.take 6).map toRow

def r096262 := (B023.c0752.drop 6).map toRow

private theorem chunk0752_rows : B023.c0752.map toRow = r096256 ++ r096262 := rfl

def r096384 := B023.c0753.map toRow

private theorem chunk0753_rows : B023.c0753.map toRow = r096384 := rfl

def r096512 := (B023.c0754.take 6).map toRow

def r096518 := (B023.c0754.drop 6).map toRow

private theorem chunk0754_rows : B023.c0754.map toRow = r096512 ++ r096518 := rfl

def r096640 := B023.c0755.map toRow

private theorem chunk0755_rows : B023.c0755.map toRow = r096640 := rfl

def r096768 := (B023.c0756.take 6).map toRow

def r096774 := (B023.c0756.drop 6).map toRow

private theorem chunk0756_rows : B023.c0756.map toRow = r096768 ++ r096774 := rfl

def r096896 := B023.c0757.map toRow

private theorem chunk0757_rows : B023.c0757.map toRow = r096896 := rfl

def r097024 := (B023.c0758.take 6).map toRow

def r097030 := (B023.c0758.drop 6).map toRow

private theorem chunk0758_rows : B023.c0758.map toRow = r097024 ++ r097030 := rfl

def r097152 := B023.c0759.map toRow

private theorem chunk0759_rows : B023.c0759.map toRow = r097152 := rfl

def r097280 := (B023.c0760.take 6).map toRow

def r097286 := (B023.c0760.drop 6).map toRow

private theorem chunk0760_rows : B023.c0760.map toRow = r097280 ++ r097286 := rfl

def r097408 := B023.c0761.map toRow

private theorem chunk0761_rows : B023.c0761.map toRow = r097408 := rfl

def r097536 := (B023.c0762.take 6).map toRow

def r097542 := (B023.c0762.drop 6).map toRow

private theorem chunk0762_rows : B023.c0762.map toRow = r097536 ++ r097542 := rfl

def r097664 := B023.c0763.map toRow

private theorem chunk0763_rows : B023.c0763.map toRow = r097664 := rfl

def r097792 := (B023.c0764.take 6).map toRow

def r097798 := (B023.c0764.drop 6).map toRow

private theorem chunk0764_rows : B023.c0764.map toRow = r097792 ++ r097798 := rfl

def r097920 := B023.c0765.map toRow

private theorem chunk0765_rows : B023.c0765.map toRow = r097920 := rfl

def r098048 := (B023.c0766.take 6).map toRow

def r098054 := (B023.c0766.drop 6).map toRow

private theorem chunk0766_rows : B023.c0766.map toRow = r098048 ++ r098054 := rfl

def r098176 := B023.c0767.map toRow

private theorem chunk0767_rows : B023.c0767.map toRow = r098176 := rfl

def seg094208 := r094208 ++ r094214 ++ r094336 ++ r094464 ++ r094470 ++ r094592 ++ r094720 ++ r094726 ++ r094848 ++ r094976 ++ r094982 ++ r095104 ++ r095232 ++ r095238 ++ r095360 ++ r095488 ++ r095494 ++ r095616 ++ r095744 ++ r095750 ++ r095872 ++ r096000 ++ r096006 ++ r096128 ++ r096256 ++ r096262 ++ r096384 ++ r096512 ++ r096518 ++ r096640 ++ r096768

def seg096774 := r096774 ++ r096896 ++ r097024 ++ r097030 ++ r097152 ++ r097280 ++ r097286 ++ r097408 ++ r097536 ++ r097542 ++ r097664 ++ r097792 ++ r097798 ++ r097920 ++ r098048 ++ r098054 ++ r098176

theorem page23_rows : B023.arcs.map toRow = seg094208 ++ seg096774 := by
  simp only [B023.arcs, List.map_append, chunk0736_rows, chunk0737_rows, chunk0738_rows, chunk0739_rows, chunk0740_rows, chunk0741_rows, chunk0742_rows, chunk0743_rows, chunk0744_rows, chunk0745_rows, chunk0746_rows, chunk0747_rows, chunk0748_rows, chunk0749_rows, chunk0750_rows, chunk0751_rows, chunk0752_rows, chunk0753_rows, chunk0754_rows, chunk0755_rows, chunk0756_rows, chunk0757_rows, chunk0758_rows, chunk0759_rows, chunk0760_rows, chunk0761_rows, chunk0762_rows, chunk0763_rows, chunk0764_rows, chunk0765_rows, chunk0766_rows, chunk0767_rows, seg094208, seg096774, List.append_assoc]

end Zimin.F42.LabelGraph
