import Zimin.Data.Full.B018
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r073728 := (B018.c0576.take 6).map toRow

def r073734 := (B018.c0576.drop 6).map toRow

private theorem chunk0576_rows : B018.c0576.map toRow = r073728 ++ r073734 := rfl

def r073856 := B018.c0577.map toRow

private theorem chunk0577_rows : B018.c0577.map toRow = r073856 := rfl

def r073984 := (B018.c0578.take 6).map toRow

def r073990 := (B018.c0578.drop 6).map toRow

private theorem chunk0578_rows : B018.c0578.map toRow = r073984 ++ r073990 := rfl

def r074112 := B018.c0579.map toRow

private theorem chunk0579_rows : B018.c0579.map toRow = r074112 := rfl

def r074240 := (B018.c0580.take 6).map toRow

def r074246 := (B018.c0580.drop 6).map toRow

private theorem chunk0580_rows : B018.c0580.map toRow = r074240 ++ r074246 := rfl

def r074368 := B018.c0581.map toRow

private theorem chunk0581_rows : B018.c0581.map toRow = r074368 := rfl

def r074496 := (B018.c0582.take 6).map toRow

def r074502 := (B018.c0582.drop 6).map toRow

private theorem chunk0582_rows : B018.c0582.map toRow = r074496 ++ r074502 := rfl

def r074624 := B018.c0583.map toRow

private theorem chunk0583_rows : B018.c0583.map toRow = r074624 := rfl

def r074752 := (B018.c0584.take 6).map toRow

def r074758 := (B018.c0584.drop 6).map toRow

private theorem chunk0584_rows : B018.c0584.map toRow = r074752 ++ r074758 := rfl

def r074880 := B018.c0585.map toRow

private theorem chunk0585_rows : B018.c0585.map toRow = r074880 := rfl

def r075008 := (B018.c0586.take 6).map toRow

def r075014 := (B018.c0586.drop 6).map toRow

private theorem chunk0586_rows : B018.c0586.map toRow = r075008 ++ r075014 := rfl

def r075136 := B018.c0587.map toRow

private theorem chunk0587_rows : B018.c0587.map toRow = r075136 := rfl

def r075264 := (B018.c0588.take 6).map toRow

def r075270 := (B018.c0588.drop 6).map toRow

private theorem chunk0588_rows : B018.c0588.map toRow = r075264 ++ r075270 := rfl

def r075392 := B018.c0589.map toRow

private theorem chunk0589_rows : B018.c0589.map toRow = r075392 := rfl

def r075520 := (B018.c0590.take 6).map toRow

def r075526 := (B018.c0590.drop 6).map toRow

private theorem chunk0590_rows : B018.c0590.map toRow = r075520 ++ r075526 := rfl

def r075648 := B018.c0591.map toRow

private theorem chunk0591_rows : B018.c0591.map toRow = r075648 := rfl

def r075776 := (B018.c0592.take 6).map toRow

def r075782 := (B018.c0592.drop 6).map toRow

private theorem chunk0592_rows : B018.c0592.map toRow = r075776 ++ r075782 := rfl

def r075904 := B018.c0593.map toRow

private theorem chunk0593_rows : B018.c0593.map toRow = r075904 := rfl

def r076032 := (B018.c0594.take 6).map toRow

def r076038 := (B018.c0594.drop 6).map toRow

private theorem chunk0594_rows : B018.c0594.map toRow = r076032 ++ r076038 := rfl

def r076160 := B018.c0595.map toRow

private theorem chunk0595_rows : B018.c0595.map toRow = r076160 := rfl

def r076288 := (B018.c0596.take 6).map toRow

def r076294 := (B018.c0596.drop 6).map toRow

private theorem chunk0596_rows : B018.c0596.map toRow = r076288 ++ r076294 := rfl

def r076416 := B018.c0597.map toRow

private theorem chunk0597_rows : B018.c0597.map toRow = r076416 := rfl

def r076544 := (B018.c0598.take 6).map toRow

def r076550 := (B018.c0598.drop 6).map toRow

private theorem chunk0598_rows : B018.c0598.map toRow = r076544 ++ r076550 := rfl

def r076672 := B018.c0599.map toRow

private theorem chunk0599_rows : B018.c0599.map toRow = r076672 := rfl

def r076800 := (B018.c0600.take 6).map toRow

def r076806 := (B018.c0600.drop 6).map toRow

private theorem chunk0600_rows : B018.c0600.map toRow = r076800 ++ r076806 := rfl

def r076928 := B018.c0601.map toRow

private theorem chunk0601_rows : B018.c0601.map toRow = r076928 := rfl

def r077056 := (B018.c0602.take 6).map toRow

def r077062 := (B018.c0602.drop 6).map toRow

private theorem chunk0602_rows : B018.c0602.map toRow = r077056 ++ r077062 := rfl

def r077184 := B018.c0603.map toRow

private theorem chunk0603_rows : B018.c0603.map toRow = r077184 := rfl

def r077312 := (B018.c0604.take 6).map toRow

def r077318 := (B018.c0604.drop 6).map toRow

private theorem chunk0604_rows : B018.c0604.map toRow = r077312 ++ r077318 := rfl

def r077440 := B018.c0605.map toRow

private theorem chunk0605_rows : B018.c0605.map toRow = r077440 := rfl

def r077568 := (B018.c0606.take 6).map toRow

def r077574 := (B018.c0606.drop 6).map toRow

private theorem chunk0606_rows : B018.c0606.map toRow = r077568 ++ r077574 := rfl

def r077696 := B018.c0607.map toRow

private theorem chunk0607_rows : B018.c0607.map toRow = r077696 := rfl

def seg073728 := r073728 ++ r073734 ++ r073856 ++ r073984 ++ r073990 ++ r074112 ++ r074240 ++ r074246 ++ r074368 ++ r074496 ++ r074502 ++ r074624 ++ r074752 ++ r074758 ++ r074880 ++ r075008 ++ r075014 ++ r075136 ++ r075264 ++ r075270 ++ r075392 ++ r075520 ++ r075526 ++ r075648 ++ r075776 ++ r075782 ++ r075904 ++ r076032 ++ r076038 ++ r076160 ++ r076288

def seg076294 := r076294 ++ r076416 ++ r076544 ++ r076550 ++ r076672 ++ r076800 ++ r076806 ++ r076928 ++ r077056 ++ r077062 ++ r077184 ++ r077312 ++ r077318 ++ r077440 ++ r077568 ++ r077574 ++ r077696

theorem page18_rows : B018.arcs.map toRow = seg073728 ++ seg076294 := by
  simp only [B018.arcs, List.map_append, chunk0576_rows, chunk0577_rows, chunk0578_rows, chunk0579_rows, chunk0580_rows, chunk0581_rows, chunk0582_rows, chunk0583_rows, chunk0584_rows, chunk0585_rows, chunk0586_rows, chunk0587_rows, chunk0588_rows, chunk0589_rows, chunk0590_rows, chunk0591_rows, chunk0592_rows, chunk0593_rows, chunk0594_rows, chunk0595_rows, chunk0596_rows, chunk0597_rows, chunk0598_rows, chunk0599_rows, chunk0600_rows, chunk0601_rows, chunk0602_rows, chunk0603_rows, chunk0604_rows, chunk0605_rows, chunk0606_rows, chunk0607_rows, seg073728, seg076294, List.append_assoc]

end Zimin.F42.LabelGraph
