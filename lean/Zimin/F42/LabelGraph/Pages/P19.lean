import Zimin.Data.Full.B019
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r077824 := (B019.c0608.take 6).map toRow

def r077830 := (B019.c0608.drop 6).map toRow

private theorem chunk0608_rows : B019.c0608.map toRow = r077824 ++ r077830 := rfl

def r077952 := B019.c0609.map toRow

private theorem chunk0609_rows : B019.c0609.map toRow = r077952 := rfl

def r078080 := (B019.c0610.take 6).map toRow

def r078086 := (B019.c0610.drop 6).map toRow

private theorem chunk0610_rows : B019.c0610.map toRow = r078080 ++ r078086 := rfl

def r078208 := B019.c0611.map toRow

private theorem chunk0611_rows : B019.c0611.map toRow = r078208 := rfl

def r078336 := (B019.c0612.take 6).map toRow

def r078342 := (B019.c0612.drop 6).map toRow

private theorem chunk0612_rows : B019.c0612.map toRow = r078336 ++ r078342 := rfl

def r078464 := B019.c0613.map toRow

private theorem chunk0613_rows : B019.c0613.map toRow = r078464 := rfl

def r078592 := (B019.c0614.take 6).map toRow

def r078598 := (B019.c0614.drop 6).map toRow

private theorem chunk0614_rows : B019.c0614.map toRow = r078592 ++ r078598 := rfl

def r078720 := B019.c0615.map toRow

private theorem chunk0615_rows : B019.c0615.map toRow = r078720 := rfl

def r078848 := (B019.c0616.take 6).map toRow

def r078854 := (B019.c0616.drop 6).map toRow

private theorem chunk0616_rows : B019.c0616.map toRow = r078848 ++ r078854 := rfl

def r078976 := B019.c0617.map toRow

private theorem chunk0617_rows : B019.c0617.map toRow = r078976 := rfl

def r079104 := (B019.c0618.take 6).map toRow

def r079110 := (B019.c0618.drop 6).map toRow

private theorem chunk0618_rows : B019.c0618.map toRow = r079104 ++ r079110 := rfl

def r079232 := B019.c0619.map toRow

private theorem chunk0619_rows : B019.c0619.map toRow = r079232 := rfl

def r079360 := (B019.c0620.take 6).map toRow

def r079366 := (B019.c0620.drop 6).map toRow

private theorem chunk0620_rows : B019.c0620.map toRow = r079360 ++ r079366 := rfl

def r079488 := B019.c0621.map toRow

private theorem chunk0621_rows : B019.c0621.map toRow = r079488 := rfl

def r079616 := (B019.c0622.take 6).map toRow

def r079622 := (B019.c0622.drop 6).map toRow

private theorem chunk0622_rows : B019.c0622.map toRow = r079616 ++ r079622 := rfl

def r079744 := B019.c0623.map toRow

private theorem chunk0623_rows : B019.c0623.map toRow = r079744 := rfl

def r079872 := (B019.c0624.take 6).map toRow

def r079878 := (B019.c0624.drop 6).map toRow

private theorem chunk0624_rows : B019.c0624.map toRow = r079872 ++ r079878 := rfl

def r080000 := B019.c0625.map toRow

private theorem chunk0625_rows : B019.c0625.map toRow = r080000 := rfl

def r080128 := (B019.c0626.take 6).map toRow

def r080134 := (B019.c0626.drop 6).map toRow

private theorem chunk0626_rows : B019.c0626.map toRow = r080128 ++ r080134 := rfl

def r080256 := B019.c0627.map toRow

private theorem chunk0627_rows : B019.c0627.map toRow = r080256 := rfl

def r080384 := (B019.c0628.take 6).map toRow

def r080390 := (B019.c0628.drop 6).map toRow

private theorem chunk0628_rows : B019.c0628.map toRow = r080384 ++ r080390 := rfl

def r080512 := B019.c0629.map toRow

private theorem chunk0629_rows : B019.c0629.map toRow = r080512 := rfl

def r080640 := (B019.c0630.take 6).map toRow

def r080646 := (B019.c0630.drop 6).map toRow

private theorem chunk0630_rows : B019.c0630.map toRow = r080640 ++ r080646 := rfl

def r080768 := B019.c0631.map toRow

private theorem chunk0631_rows : B019.c0631.map toRow = r080768 := rfl

def r080896 := (B019.c0632.take 6).map toRow

def r080902 := (B019.c0632.drop 6).map toRow

private theorem chunk0632_rows : B019.c0632.map toRow = r080896 ++ r080902 := rfl

def r081024 := B019.c0633.map toRow

private theorem chunk0633_rows : B019.c0633.map toRow = r081024 := rfl

def r081152 := (B019.c0634.take 6).map toRow

def r081158 := (B019.c0634.drop 6).map toRow

private theorem chunk0634_rows : B019.c0634.map toRow = r081152 ++ r081158 := rfl

def r081280 := B019.c0635.map toRow

private theorem chunk0635_rows : B019.c0635.map toRow = r081280 := rfl

def r081408 := (B019.c0636.take 6).map toRow

def r081414 := (B019.c0636.drop 6).map toRow

private theorem chunk0636_rows : B019.c0636.map toRow = r081408 ++ r081414 := rfl

def r081536 := B019.c0637.map toRow

private theorem chunk0637_rows : B019.c0637.map toRow = r081536 := rfl

def r081664 := (B019.c0638.take 6).map toRow

def r081670 := (B019.c0638.drop 6).map toRow

private theorem chunk0638_rows : B019.c0638.map toRow = r081664 ++ r081670 := rfl

def r081792 := B019.c0639.map toRow

private theorem chunk0639_rows : B019.c0639.map toRow = r081792 := rfl

def seg077824 := r077824 ++ r077830 ++ r077952 ++ r078080 ++ r078086 ++ r078208 ++ r078336 ++ r078342 ++ r078464 ++ r078592 ++ r078598 ++ r078720 ++ r078848 ++ r078854 ++ r078976 ++ r079104 ++ r079110 ++ r079232 ++ r079360 ++ r079366 ++ r079488 ++ r079616 ++ r079622 ++ r079744 ++ r079872 ++ r079878 ++ r080000 ++ r080128 ++ r080134 ++ r080256 ++ r080384

def seg080390 := r080390 ++ r080512 ++ r080640 ++ r080646 ++ r080768 ++ r080896 ++ r080902 ++ r081024 ++ r081152 ++ r081158 ++ r081280 ++ r081408 ++ r081414 ++ r081536 ++ r081664 ++ r081670 ++ r081792

theorem page19_rows : B019.arcs.map toRow = seg077824 ++ seg080390 := by
  simp only [B019.arcs, List.map_append, chunk0608_rows, chunk0609_rows, chunk0610_rows, chunk0611_rows, chunk0612_rows, chunk0613_rows, chunk0614_rows, chunk0615_rows, chunk0616_rows, chunk0617_rows, chunk0618_rows, chunk0619_rows, chunk0620_rows, chunk0621_rows, chunk0622_rows, chunk0623_rows, chunk0624_rows, chunk0625_rows, chunk0626_rows, chunk0627_rows, chunk0628_rows, chunk0629_rows, chunk0630_rows, chunk0631_rows, chunk0632_rows, chunk0633_rows, chunk0634_rows, chunk0635_rows, chunk0636_rows, chunk0637_rows, chunk0638_rows, chunk0639_rows, seg077824, seg080390, List.append_assoc]

end Zimin.F42.LabelGraph
