import Zimin.Data.Full.B022
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r090112 := (B022.c0704.take 6).map toRow

def r090118 := (B022.c0704.drop 6).map toRow

private theorem chunk0704_rows : B022.c0704.map toRow = r090112 ++ r090118 := rfl

def r090240 := B022.c0705.map toRow

private theorem chunk0705_rows : B022.c0705.map toRow = r090240 := rfl

def r090368 := (B022.c0706.take 6).map toRow

def r090374 := (B022.c0706.drop 6).map toRow

private theorem chunk0706_rows : B022.c0706.map toRow = r090368 ++ r090374 := rfl

def r090496 := B022.c0707.map toRow

private theorem chunk0707_rows : B022.c0707.map toRow = r090496 := rfl

def r090624 := (B022.c0708.take 6).map toRow

def r090630 := (B022.c0708.drop 6).map toRow

private theorem chunk0708_rows : B022.c0708.map toRow = r090624 ++ r090630 := rfl

def r090752 := B022.c0709.map toRow

private theorem chunk0709_rows : B022.c0709.map toRow = r090752 := rfl

def r090880 := (B022.c0710.take 6).map toRow

def r090886 := (B022.c0710.drop 6).map toRow

private theorem chunk0710_rows : B022.c0710.map toRow = r090880 ++ r090886 := rfl

def r091008 := B022.c0711.map toRow

private theorem chunk0711_rows : B022.c0711.map toRow = r091008 := rfl

def r091136 := (B022.c0712.take 6).map toRow

def r091142 := (B022.c0712.drop 6).map toRow

private theorem chunk0712_rows : B022.c0712.map toRow = r091136 ++ r091142 := rfl

def r091264 := B022.c0713.map toRow

private theorem chunk0713_rows : B022.c0713.map toRow = r091264 := rfl

def r091392 := (B022.c0714.take 6).map toRow

def r091398 := (B022.c0714.drop 6).map toRow

private theorem chunk0714_rows : B022.c0714.map toRow = r091392 ++ r091398 := rfl

def r091520 := B022.c0715.map toRow

private theorem chunk0715_rows : B022.c0715.map toRow = r091520 := rfl

def r091648 := (B022.c0716.take 6).map toRow

def r091654 := (B022.c0716.drop 6).map toRow

private theorem chunk0716_rows : B022.c0716.map toRow = r091648 ++ r091654 := rfl

def r091776 := B022.c0717.map toRow

private theorem chunk0717_rows : B022.c0717.map toRow = r091776 := rfl

def r091904 := (B022.c0718.take 6).map toRow

def r091910 := (B022.c0718.drop 6).map toRow

private theorem chunk0718_rows : B022.c0718.map toRow = r091904 ++ r091910 := rfl

def r092032 := B022.c0719.map toRow

private theorem chunk0719_rows : B022.c0719.map toRow = r092032 := rfl

def r092160 := (B022.c0720.take 6).map toRow

def r092166 := (B022.c0720.drop 6).map toRow

private theorem chunk0720_rows : B022.c0720.map toRow = r092160 ++ r092166 := rfl

def r092288 := B022.c0721.map toRow

private theorem chunk0721_rows : B022.c0721.map toRow = r092288 := rfl

def r092416 := (B022.c0722.take 6).map toRow

def r092422 := (B022.c0722.drop 6).map toRow

private theorem chunk0722_rows : B022.c0722.map toRow = r092416 ++ r092422 := rfl

def r092544 := B022.c0723.map toRow

private theorem chunk0723_rows : B022.c0723.map toRow = r092544 := rfl

def r092672 := (B022.c0724.take 6).map toRow

def r092678 := (B022.c0724.drop 6).map toRow

private theorem chunk0724_rows : B022.c0724.map toRow = r092672 ++ r092678 := rfl

def r092800 := B022.c0725.map toRow

private theorem chunk0725_rows : B022.c0725.map toRow = r092800 := rfl

def r092928 := (B022.c0726.take 6).map toRow

def r092934 := (B022.c0726.drop 6).map toRow

private theorem chunk0726_rows : B022.c0726.map toRow = r092928 ++ r092934 := rfl

def r093056 := B022.c0727.map toRow

private theorem chunk0727_rows : B022.c0727.map toRow = r093056 := rfl

def r093184 := (B022.c0728.take 6).map toRow

def r093190 := (B022.c0728.drop 6).map toRow

private theorem chunk0728_rows : B022.c0728.map toRow = r093184 ++ r093190 := rfl

def r093312 := B022.c0729.map toRow

private theorem chunk0729_rows : B022.c0729.map toRow = r093312 := rfl

def r093440 := (B022.c0730.take 6).map toRow

def r093446 := (B022.c0730.drop 6).map toRow

private theorem chunk0730_rows : B022.c0730.map toRow = r093440 ++ r093446 := rfl

def r093568 := B022.c0731.map toRow

private theorem chunk0731_rows : B022.c0731.map toRow = r093568 := rfl

def r093696 := (B022.c0732.take 6).map toRow

def r093702 := (B022.c0732.drop 6).map toRow

private theorem chunk0732_rows : B022.c0732.map toRow = r093696 ++ r093702 := rfl

def r093824 := B022.c0733.map toRow

private theorem chunk0733_rows : B022.c0733.map toRow = r093824 := rfl

def r093952 := (B022.c0734.take 6).map toRow

def r093958 := (B022.c0734.drop 6).map toRow

private theorem chunk0734_rows : B022.c0734.map toRow = r093952 ++ r093958 := rfl

def r094080 := B022.c0735.map toRow

private theorem chunk0735_rows : B022.c0735.map toRow = r094080 := rfl

def seg090112 := r090112 ++ r090118 ++ r090240 ++ r090368 ++ r090374 ++ r090496 ++ r090624 ++ r090630 ++ r090752 ++ r090880 ++ r090886 ++ r091008 ++ r091136 ++ r091142 ++ r091264 ++ r091392 ++ r091398 ++ r091520 ++ r091648 ++ r091654 ++ r091776 ++ r091904 ++ r091910 ++ r092032 ++ r092160 ++ r092166 ++ r092288 ++ r092416 ++ r092422 ++ r092544 ++ r092672

def seg092678 := r092678 ++ r092800 ++ r092928 ++ r092934 ++ r093056 ++ r093184 ++ r093190 ++ r093312 ++ r093440 ++ r093446 ++ r093568 ++ r093696 ++ r093702 ++ r093824 ++ r093952 ++ r093958 ++ r094080

theorem page22_rows : B022.arcs.map toRow = seg090112 ++ seg092678 := by
  simp only [B022.arcs, List.map_append, chunk0704_rows, chunk0705_rows, chunk0706_rows, chunk0707_rows, chunk0708_rows, chunk0709_rows, chunk0710_rows, chunk0711_rows, chunk0712_rows, chunk0713_rows, chunk0714_rows, chunk0715_rows, chunk0716_rows, chunk0717_rows, chunk0718_rows, chunk0719_rows, chunk0720_rows, chunk0721_rows, chunk0722_rows, chunk0723_rows, chunk0724_rows, chunk0725_rows, chunk0726_rows, chunk0727_rows, chunk0728_rows, chunk0729_rows, chunk0730_rows, chunk0731_rows, chunk0732_rows, chunk0733_rows, chunk0734_rows, chunk0735_rows, seg090112, seg092678, List.append_assoc]

end Zimin.F42.LabelGraph
