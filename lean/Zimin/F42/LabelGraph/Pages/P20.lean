import Zimin.Data.Full.B020
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r081920 := (B020.c0640.take 6).map toRow

def r081926 := (B020.c0640.drop 6).map toRow

private theorem chunk0640_rows : B020.c0640.map toRow = r081920 ++ r081926 := rfl

def r082048 := B020.c0641.map toRow

private theorem chunk0641_rows : B020.c0641.map toRow = r082048 := rfl

def r082176 := (B020.c0642.take 6).map toRow

def r082182 := (B020.c0642.drop 6).map toRow

private theorem chunk0642_rows : B020.c0642.map toRow = r082176 ++ r082182 := rfl

def r082304 := B020.c0643.map toRow

private theorem chunk0643_rows : B020.c0643.map toRow = r082304 := rfl

def r082432 := (B020.c0644.take 6).map toRow

def r082438 := (B020.c0644.drop 6).map toRow

private theorem chunk0644_rows : B020.c0644.map toRow = r082432 ++ r082438 := rfl

def r082560 := B020.c0645.map toRow

private theorem chunk0645_rows : B020.c0645.map toRow = r082560 := rfl

def r082688 := (B020.c0646.take 6).map toRow

def r082694 := (B020.c0646.drop 6).map toRow

private theorem chunk0646_rows : B020.c0646.map toRow = r082688 ++ r082694 := rfl

def r082816 := B020.c0647.map toRow

private theorem chunk0647_rows : B020.c0647.map toRow = r082816 := rfl

def r082944 := (B020.c0648.take 6).map toRow

def r082950 := (B020.c0648.drop 6).map toRow

private theorem chunk0648_rows : B020.c0648.map toRow = r082944 ++ r082950 := rfl

def r083072 := B020.c0649.map toRow

private theorem chunk0649_rows : B020.c0649.map toRow = r083072 := rfl

def r083200 := (B020.c0650.take 6).map toRow

def r083206 := (B020.c0650.drop 6).map toRow

private theorem chunk0650_rows : B020.c0650.map toRow = r083200 ++ r083206 := rfl

def r083328 := B020.c0651.map toRow

private theorem chunk0651_rows : B020.c0651.map toRow = r083328 := rfl

def r083456 := (B020.c0652.take 6).map toRow

def r083462 := (B020.c0652.drop 6).map toRow

private theorem chunk0652_rows : B020.c0652.map toRow = r083456 ++ r083462 := rfl

def r083584 := B020.c0653.map toRow

private theorem chunk0653_rows : B020.c0653.map toRow = r083584 := rfl

def r083712 := (B020.c0654.take 6).map toRow

def r083718 := (B020.c0654.drop 6).map toRow

private theorem chunk0654_rows : B020.c0654.map toRow = r083712 ++ r083718 := rfl

def r083840 := B020.c0655.map toRow

private theorem chunk0655_rows : B020.c0655.map toRow = r083840 := rfl

def r083968 := (B020.c0656.take 6).map toRow

def r083974 := (B020.c0656.drop 6).map toRow

private theorem chunk0656_rows : B020.c0656.map toRow = r083968 ++ r083974 := rfl

def r084096 := B020.c0657.map toRow

private theorem chunk0657_rows : B020.c0657.map toRow = r084096 := rfl

def r084224 := (B020.c0658.take 6).map toRow

def r084230 := (B020.c0658.drop 6).map toRow

private theorem chunk0658_rows : B020.c0658.map toRow = r084224 ++ r084230 := rfl

def r084352 := B020.c0659.map toRow

private theorem chunk0659_rows : B020.c0659.map toRow = r084352 := rfl

def r084480 := (B020.c0660.take 6).map toRow

def r084486 := (B020.c0660.drop 6).map toRow

private theorem chunk0660_rows : B020.c0660.map toRow = r084480 ++ r084486 := rfl

def r084608 := B020.c0661.map toRow

private theorem chunk0661_rows : B020.c0661.map toRow = r084608 := rfl

def r084736 := (B020.c0662.take 6).map toRow

def r084742 := (B020.c0662.drop 6).map toRow

private theorem chunk0662_rows : B020.c0662.map toRow = r084736 ++ r084742 := rfl

def r084864 := B020.c0663.map toRow

private theorem chunk0663_rows : B020.c0663.map toRow = r084864 := rfl

def r084992 := (B020.c0664.take 6).map toRow

def r084998 := (B020.c0664.drop 6).map toRow

private theorem chunk0664_rows : B020.c0664.map toRow = r084992 ++ r084998 := rfl

def r085120 := B020.c0665.map toRow

private theorem chunk0665_rows : B020.c0665.map toRow = r085120 := rfl

def r085248 := (B020.c0666.take 6).map toRow

def r085254 := (B020.c0666.drop 6).map toRow

private theorem chunk0666_rows : B020.c0666.map toRow = r085248 ++ r085254 := rfl

def r085376 := B020.c0667.map toRow

private theorem chunk0667_rows : B020.c0667.map toRow = r085376 := rfl

def r085504 := (B020.c0668.take 6).map toRow

def r085510 := (B020.c0668.drop 6).map toRow

private theorem chunk0668_rows : B020.c0668.map toRow = r085504 ++ r085510 := rfl

def r085632 := B020.c0669.map toRow

private theorem chunk0669_rows : B020.c0669.map toRow = r085632 := rfl

def r085760 := (B020.c0670.take 6).map toRow

def r085766 := (B020.c0670.drop 6).map toRow

private theorem chunk0670_rows : B020.c0670.map toRow = r085760 ++ r085766 := rfl

def r085888 := B020.c0671.map toRow

private theorem chunk0671_rows : B020.c0671.map toRow = r085888 := rfl

def seg081920 := r081920 ++ r081926 ++ r082048 ++ r082176 ++ r082182 ++ r082304 ++ r082432 ++ r082438 ++ r082560 ++ r082688 ++ r082694 ++ r082816 ++ r082944 ++ r082950 ++ r083072 ++ r083200 ++ r083206 ++ r083328 ++ r083456 ++ r083462 ++ r083584 ++ r083712 ++ r083718 ++ r083840 ++ r083968 ++ r083974 ++ r084096 ++ r084224 ++ r084230 ++ r084352 ++ r084480

def seg084486 := r084486 ++ r084608 ++ r084736 ++ r084742 ++ r084864 ++ r084992 ++ r084998 ++ r085120 ++ r085248 ++ r085254 ++ r085376 ++ r085504 ++ r085510 ++ r085632 ++ r085760 ++ r085766 ++ r085888

theorem page20_rows : B020.arcs.map toRow = seg081920 ++ seg084486 := by
  simp only [B020.arcs, List.map_append, chunk0640_rows, chunk0641_rows, chunk0642_rows, chunk0643_rows, chunk0644_rows, chunk0645_rows, chunk0646_rows, chunk0647_rows, chunk0648_rows, chunk0649_rows, chunk0650_rows, chunk0651_rows, chunk0652_rows, chunk0653_rows, chunk0654_rows, chunk0655_rows, chunk0656_rows, chunk0657_rows, chunk0658_rows, chunk0659_rows, chunk0660_rows, chunk0661_rows, chunk0662_rows, chunk0663_rows, chunk0664_rows, chunk0665_rows, chunk0666_rows, chunk0667_rows, chunk0668_rows, chunk0669_rows, chunk0670_rows, chunk0671_rows, seg081920, seg084486, List.append_assoc]

end Zimin.F42.LabelGraph
