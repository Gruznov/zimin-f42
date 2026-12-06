import Zimin.Data.Full.B024
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r098304 := (B024.c0768.take 6).map toRow

def r098310 := (B024.c0768.drop 6).map toRow

private theorem chunk0768_rows : B024.c0768.map toRow = r098304 ++ r098310 := rfl

def r098432 := B024.c0769.map toRow

private theorem chunk0769_rows : B024.c0769.map toRow = r098432 := rfl

def r098560 := (B024.c0770.take 6).map toRow

def r098566 := (B024.c0770.drop 6).map toRow

private theorem chunk0770_rows : B024.c0770.map toRow = r098560 ++ r098566 := rfl

def r098688 := B024.c0771.map toRow

private theorem chunk0771_rows : B024.c0771.map toRow = r098688 := rfl

def r098816 := (B024.c0772.take 6).map toRow

def r098822 := (B024.c0772.drop 6).map toRow

private theorem chunk0772_rows : B024.c0772.map toRow = r098816 ++ r098822 := rfl

def r098944 := B024.c0773.map toRow

private theorem chunk0773_rows : B024.c0773.map toRow = r098944 := rfl

def r099072 := (B024.c0774.take 6).map toRow

def r099078 := (B024.c0774.drop 6).map toRow

private theorem chunk0774_rows : B024.c0774.map toRow = r099072 ++ r099078 := rfl

def r099200 := B024.c0775.map toRow

private theorem chunk0775_rows : B024.c0775.map toRow = r099200 := rfl

def r099328 := (B024.c0776.take 6).map toRow

def r099334 := (B024.c0776.drop 6).map toRow

private theorem chunk0776_rows : B024.c0776.map toRow = r099328 ++ r099334 := rfl

def r099456 := B024.c0777.map toRow

private theorem chunk0777_rows : B024.c0777.map toRow = r099456 := rfl

def r099584 := (B024.c0778.take 6).map toRow

def r099590 := (B024.c0778.drop 6).map toRow

private theorem chunk0778_rows : B024.c0778.map toRow = r099584 ++ r099590 := rfl

def r099712 := B024.c0779.map toRow

private theorem chunk0779_rows : B024.c0779.map toRow = r099712 := rfl

def r099840 := (B024.c0780.take 6).map toRow

def r099846 := (B024.c0780.drop 6).map toRow

private theorem chunk0780_rows : B024.c0780.map toRow = r099840 ++ r099846 := rfl

def r099968 := B024.c0781.map toRow

private theorem chunk0781_rows : B024.c0781.map toRow = r099968 := rfl

def r100096 := (B024.c0782.take 6).map toRow

def r100102 := (B024.c0782.drop 6).map toRow

private theorem chunk0782_rows : B024.c0782.map toRow = r100096 ++ r100102 := rfl

def r100224 := B024.c0783.map toRow

private theorem chunk0783_rows : B024.c0783.map toRow = r100224 := rfl

def r100352 := (B024.c0784.take 6).map toRow

def r100358 := (B024.c0784.drop 6).map toRow

private theorem chunk0784_rows : B024.c0784.map toRow = r100352 ++ r100358 := rfl

def r100480 := B024.c0785.map toRow

private theorem chunk0785_rows : B024.c0785.map toRow = r100480 := rfl

def r100608 := (B024.c0786.take 6).map toRow

def r100614 := (B024.c0786.drop 6).map toRow

private theorem chunk0786_rows : B024.c0786.map toRow = r100608 ++ r100614 := rfl

def r100736 := B024.c0787.map toRow

private theorem chunk0787_rows : B024.c0787.map toRow = r100736 := rfl

def r100864 := (B024.c0788.take 6).map toRow

def r100870 := (B024.c0788.drop 6).map toRow

private theorem chunk0788_rows : B024.c0788.map toRow = r100864 ++ r100870 := rfl

def r100992 := B024.c0789.map toRow

private theorem chunk0789_rows : B024.c0789.map toRow = r100992 := rfl

def r101120 := (B024.c0790.take 6).map toRow

def r101126 := (B024.c0790.drop 6).map toRow

private theorem chunk0790_rows : B024.c0790.map toRow = r101120 ++ r101126 := rfl

def r101248 := B024.c0791.map toRow

private theorem chunk0791_rows : B024.c0791.map toRow = r101248 := rfl

def r101376 := (B024.c0792.take 6).map toRow

def r101382 := (B024.c0792.drop 6).map toRow

private theorem chunk0792_rows : B024.c0792.map toRow = r101376 ++ r101382 := rfl

def r101504 := B024.c0793.map toRow

private theorem chunk0793_rows : B024.c0793.map toRow = r101504 := rfl

def r101632 := (B024.c0794.take 6).map toRow

def r101638 := (B024.c0794.drop 6).map toRow

private theorem chunk0794_rows : B024.c0794.map toRow = r101632 ++ r101638 := rfl

def r101760 := B024.c0795.map toRow

private theorem chunk0795_rows : B024.c0795.map toRow = r101760 := rfl

def r101888 := (B024.c0796.take 6).map toRow

def r101894 := (B024.c0796.drop 6).map toRow

private theorem chunk0796_rows : B024.c0796.map toRow = r101888 ++ r101894 := rfl

def r102016 := B024.c0797.map toRow

private theorem chunk0797_rows : B024.c0797.map toRow = r102016 := rfl

def r102144 := (B024.c0798.take 6).map toRow

def r102150 := (B024.c0798.drop 6).map toRow

private theorem chunk0798_rows : B024.c0798.map toRow = r102144 ++ r102150 := rfl

def r102272 := B024.c0799.map toRow

private theorem chunk0799_rows : B024.c0799.map toRow = r102272 := rfl

def seg098304 := r098304 ++ r098310 ++ r098432 ++ r098560 ++ r098566 ++ r098688 ++ r098816 ++ r098822 ++ r098944 ++ r099072 ++ r099078 ++ r099200 ++ r099328 ++ r099334 ++ r099456 ++ r099584 ++ r099590 ++ r099712 ++ r099840 ++ r099846 ++ r099968 ++ r100096 ++ r100102 ++ r100224 ++ r100352 ++ r100358 ++ r100480 ++ r100608 ++ r100614 ++ r100736 ++ r100864

def seg100870 := r100870 ++ r100992 ++ r101120 ++ r101126 ++ r101248 ++ r101376 ++ r101382 ++ r101504 ++ r101632 ++ r101638 ++ r101760 ++ r101888 ++ r101894 ++ r102016 ++ r102144 ++ r102150 ++ r102272

theorem page24_rows : B024.arcs.map toRow = seg098304 ++ seg100870 := by
  simp only [B024.arcs, List.map_append, chunk0768_rows, chunk0769_rows, chunk0770_rows, chunk0771_rows, chunk0772_rows, chunk0773_rows, chunk0774_rows, chunk0775_rows, chunk0776_rows, chunk0777_rows, chunk0778_rows, chunk0779_rows, chunk0780_rows, chunk0781_rows, chunk0782_rows, chunk0783_rows, chunk0784_rows, chunk0785_rows, chunk0786_rows, chunk0787_rows, chunk0788_rows, chunk0789_rows, chunk0790_rows, chunk0791_rows, chunk0792_rows, chunk0793_rows, chunk0794_rows, chunk0795_rows, chunk0796_rows, chunk0797_rows, chunk0798_rows, chunk0799_rows, seg098304, seg100870, List.append_assoc]

end Zimin.F42.LabelGraph
