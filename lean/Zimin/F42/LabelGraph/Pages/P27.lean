import Zimin.Data.Full.B027
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r110592 := (B027.c0864.take 6).map toRow

def r110598 := (B027.c0864.drop 6).map toRow

private theorem chunk0864_rows : B027.c0864.map toRow = r110592 ++ r110598 := rfl

def r110720 := B027.c0865.map toRow

private theorem chunk0865_rows : B027.c0865.map toRow = r110720 := rfl

def r110848 := (B027.c0866.take 6).map toRow

def r110854 := (B027.c0866.drop 6).map toRow

private theorem chunk0866_rows : B027.c0866.map toRow = r110848 ++ r110854 := rfl

def r110976 := B027.c0867.map toRow

private theorem chunk0867_rows : B027.c0867.map toRow = r110976 := rfl

def r111104 := (B027.c0868.take 6).map toRow

def r111110 := (B027.c0868.drop 6).map toRow

private theorem chunk0868_rows : B027.c0868.map toRow = r111104 ++ r111110 := rfl

def r111232 := B027.c0869.map toRow

private theorem chunk0869_rows : B027.c0869.map toRow = r111232 := rfl

def r111360 := (B027.c0870.take 6).map toRow

def r111366 := (B027.c0870.drop 6).map toRow

private theorem chunk0870_rows : B027.c0870.map toRow = r111360 ++ r111366 := rfl

def r111488 := B027.c0871.map toRow

private theorem chunk0871_rows : B027.c0871.map toRow = r111488 := rfl

def r111616 := (B027.c0872.take 6).map toRow

def r111622 := (B027.c0872.drop 6).map toRow

private theorem chunk0872_rows : B027.c0872.map toRow = r111616 ++ r111622 := rfl

def r111744 := B027.c0873.map toRow

private theorem chunk0873_rows : B027.c0873.map toRow = r111744 := rfl

def r111872 := (B027.c0874.take 6).map toRow

def r111878 := (B027.c0874.drop 6).map toRow

private theorem chunk0874_rows : B027.c0874.map toRow = r111872 ++ r111878 := rfl

def r112000 := B027.c0875.map toRow

private theorem chunk0875_rows : B027.c0875.map toRow = r112000 := rfl

def r112128 := (B027.c0876.take 6).map toRow

def r112134 := (B027.c0876.drop 6).map toRow

private theorem chunk0876_rows : B027.c0876.map toRow = r112128 ++ r112134 := rfl

def r112256 := B027.c0877.map toRow

private theorem chunk0877_rows : B027.c0877.map toRow = r112256 := rfl

def r112384 := (B027.c0878.take 6).map toRow

def r112390 := (B027.c0878.drop 6).map toRow

private theorem chunk0878_rows : B027.c0878.map toRow = r112384 ++ r112390 := rfl

def r112512 := B027.c0879.map toRow

private theorem chunk0879_rows : B027.c0879.map toRow = r112512 := rfl

def r112640 := (B027.c0880.take 6).map toRow

def r112646 := (B027.c0880.drop 6).map toRow

private theorem chunk0880_rows : B027.c0880.map toRow = r112640 ++ r112646 := rfl

def r112768 := B027.c0881.map toRow

private theorem chunk0881_rows : B027.c0881.map toRow = r112768 := rfl

def r112896 := (B027.c0882.take 6).map toRow

def r112902 := (B027.c0882.drop 6).map toRow

private theorem chunk0882_rows : B027.c0882.map toRow = r112896 ++ r112902 := rfl

def r113024 := B027.c0883.map toRow

private theorem chunk0883_rows : B027.c0883.map toRow = r113024 := rfl

def r113152 := (B027.c0884.take 6).map toRow

def r113158 := (B027.c0884.drop 6).map toRow

private theorem chunk0884_rows : B027.c0884.map toRow = r113152 ++ r113158 := rfl

def r113280 := B027.c0885.map toRow

private theorem chunk0885_rows : B027.c0885.map toRow = r113280 := rfl

def r113408 := (B027.c0886.take 6).map toRow

def r113414 := (B027.c0886.drop 6).map toRow

private theorem chunk0886_rows : B027.c0886.map toRow = r113408 ++ r113414 := rfl

def r113536 := B027.c0887.map toRow

private theorem chunk0887_rows : B027.c0887.map toRow = r113536 := rfl

def r113664 := (B027.c0888.take 6).map toRow

def r113670 := (B027.c0888.drop 6).map toRow

private theorem chunk0888_rows : B027.c0888.map toRow = r113664 ++ r113670 := rfl

def r113792 := B027.c0889.map toRow

private theorem chunk0889_rows : B027.c0889.map toRow = r113792 := rfl

def r113920 := (B027.c0890.take 6).map toRow

def r113926 := (B027.c0890.drop 6).map toRow

private theorem chunk0890_rows : B027.c0890.map toRow = r113920 ++ r113926 := rfl

def r114048 := B027.c0891.map toRow

private theorem chunk0891_rows : B027.c0891.map toRow = r114048 := rfl

def r114176 := (B027.c0892.take 6).map toRow

def r114182 := (B027.c0892.drop 6).map toRow

private theorem chunk0892_rows : B027.c0892.map toRow = r114176 ++ r114182 := rfl

def r114304 := B027.c0893.map toRow

private theorem chunk0893_rows : B027.c0893.map toRow = r114304 := rfl

def r114432 := (B027.c0894.take 6).map toRow

def r114438 := (B027.c0894.drop 6).map toRow

private theorem chunk0894_rows : B027.c0894.map toRow = r114432 ++ r114438 := rfl

def r114560 := B027.c0895.map toRow

private theorem chunk0895_rows : B027.c0895.map toRow = r114560 := rfl

def seg110592 := r110592 ++ r110598 ++ r110720 ++ r110848 ++ r110854 ++ r110976 ++ r111104 ++ r111110 ++ r111232 ++ r111360 ++ r111366 ++ r111488 ++ r111616 ++ r111622 ++ r111744 ++ r111872 ++ r111878 ++ r112000 ++ r112128 ++ r112134 ++ r112256 ++ r112384 ++ r112390 ++ r112512 ++ r112640 ++ r112646 ++ r112768 ++ r112896 ++ r112902 ++ r113024 ++ r113152

def seg113158 := r113158 ++ r113280 ++ r113408 ++ r113414 ++ r113536 ++ r113664 ++ r113670 ++ r113792 ++ r113920 ++ r113926 ++ r114048 ++ r114176 ++ r114182 ++ r114304 ++ r114432 ++ r114438 ++ r114560

theorem page27_rows : B027.arcs.map toRow = seg110592 ++ seg113158 := by
  simp only [B027.arcs, List.map_append, chunk0864_rows, chunk0865_rows, chunk0866_rows, chunk0867_rows, chunk0868_rows, chunk0869_rows, chunk0870_rows, chunk0871_rows, chunk0872_rows, chunk0873_rows, chunk0874_rows, chunk0875_rows, chunk0876_rows, chunk0877_rows, chunk0878_rows, chunk0879_rows, chunk0880_rows, chunk0881_rows, chunk0882_rows, chunk0883_rows, chunk0884_rows, chunk0885_rows, chunk0886_rows, chunk0887_rows, chunk0888_rows, chunk0889_rows, chunk0890_rows, chunk0891_rows, chunk0892_rows, chunk0893_rows, chunk0894_rows, chunk0895_rows, seg110592, seg113158, List.append_assoc]

end Zimin.F42.LabelGraph
