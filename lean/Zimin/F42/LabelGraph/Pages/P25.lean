import Zimin.Data.Full.B025
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r102400 := (B025.c0800.take 6).map toRow

def r102406 := (B025.c0800.drop 6).map toRow

private theorem chunk0800_rows : B025.c0800.map toRow = r102400 ++ r102406 := rfl

def r102528 := B025.c0801.map toRow

private theorem chunk0801_rows : B025.c0801.map toRow = r102528 := rfl

def r102656 := (B025.c0802.take 6).map toRow

def r102662 := (B025.c0802.drop 6).map toRow

private theorem chunk0802_rows : B025.c0802.map toRow = r102656 ++ r102662 := rfl

def r102784 := B025.c0803.map toRow

private theorem chunk0803_rows : B025.c0803.map toRow = r102784 := rfl

def r102912 := (B025.c0804.take 6).map toRow

def r102918 := (B025.c0804.drop 6).map toRow

private theorem chunk0804_rows : B025.c0804.map toRow = r102912 ++ r102918 := rfl

def r103040 := B025.c0805.map toRow

private theorem chunk0805_rows : B025.c0805.map toRow = r103040 := rfl

def r103168 := (B025.c0806.take 6).map toRow

def r103174 := (B025.c0806.drop 6).map toRow

private theorem chunk0806_rows : B025.c0806.map toRow = r103168 ++ r103174 := rfl

def r103296 := B025.c0807.map toRow

private theorem chunk0807_rows : B025.c0807.map toRow = r103296 := rfl

def r103424 := (B025.c0808.take 6).map toRow

def r103430 := (B025.c0808.drop 6).map toRow

private theorem chunk0808_rows : B025.c0808.map toRow = r103424 ++ r103430 := rfl

def r103552 := B025.c0809.map toRow

private theorem chunk0809_rows : B025.c0809.map toRow = r103552 := rfl

def r103680 := (B025.c0810.take 6).map toRow

def r103686 := (B025.c0810.drop 6).map toRow

private theorem chunk0810_rows : B025.c0810.map toRow = r103680 ++ r103686 := rfl

def r103808 := B025.c0811.map toRow

private theorem chunk0811_rows : B025.c0811.map toRow = r103808 := rfl

def r103936 := (B025.c0812.take 6).map toRow

def r103942 := (B025.c0812.drop 6).map toRow

private theorem chunk0812_rows : B025.c0812.map toRow = r103936 ++ r103942 := rfl

def r104064 := B025.c0813.map toRow

private theorem chunk0813_rows : B025.c0813.map toRow = r104064 := rfl

def r104192 := (B025.c0814.take 6).map toRow

def r104198 := (B025.c0814.drop 6).map toRow

private theorem chunk0814_rows : B025.c0814.map toRow = r104192 ++ r104198 := rfl

def r104320 := B025.c0815.map toRow

private theorem chunk0815_rows : B025.c0815.map toRow = r104320 := rfl

def r104448 := (B025.c0816.take 6).map toRow

def r104454 := (B025.c0816.drop 6).map toRow

private theorem chunk0816_rows : B025.c0816.map toRow = r104448 ++ r104454 := rfl

def r104576 := B025.c0817.map toRow

private theorem chunk0817_rows : B025.c0817.map toRow = r104576 := rfl

def r104704 := (B025.c0818.take 6).map toRow

def r104710 := (B025.c0818.drop 6).map toRow

private theorem chunk0818_rows : B025.c0818.map toRow = r104704 ++ r104710 := rfl

def r104832 := B025.c0819.map toRow

private theorem chunk0819_rows : B025.c0819.map toRow = r104832 := rfl

def r104960 := (B025.c0820.take 6).map toRow

def r104966 := (B025.c0820.drop 6).map toRow

private theorem chunk0820_rows : B025.c0820.map toRow = r104960 ++ r104966 := rfl

def r105088 := B025.c0821.map toRow

private theorem chunk0821_rows : B025.c0821.map toRow = r105088 := rfl

def r105216 := (B025.c0822.take 6).map toRow

def r105222 := (B025.c0822.drop 6).map toRow

private theorem chunk0822_rows : B025.c0822.map toRow = r105216 ++ r105222 := rfl

def r105344 := B025.c0823.map toRow

private theorem chunk0823_rows : B025.c0823.map toRow = r105344 := rfl

def r105472 := (B025.c0824.take 6).map toRow

def r105478 := (B025.c0824.drop 6).map toRow

private theorem chunk0824_rows : B025.c0824.map toRow = r105472 ++ r105478 := rfl

def r105600 := B025.c0825.map toRow

private theorem chunk0825_rows : B025.c0825.map toRow = r105600 := rfl

def r105728 := (B025.c0826.take 6).map toRow

def r105734 := (B025.c0826.drop 6).map toRow

private theorem chunk0826_rows : B025.c0826.map toRow = r105728 ++ r105734 := rfl

def r105856 := B025.c0827.map toRow

private theorem chunk0827_rows : B025.c0827.map toRow = r105856 := rfl

def r105984 := (B025.c0828.take 6).map toRow

def r105990 := (B025.c0828.drop 6).map toRow

private theorem chunk0828_rows : B025.c0828.map toRow = r105984 ++ r105990 := rfl

def r106112 := B025.c0829.map toRow

private theorem chunk0829_rows : B025.c0829.map toRow = r106112 := rfl

def r106240 := (B025.c0830.take 6).map toRow

def r106246 := (B025.c0830.drop 6).map toRow

private theorem chunk0830_rows : B025.c0830.map toRow = r106240 ++ r106246 := rfl

def r106368 := B025.c0831.map toRow

private theorem chunk0831_rows : B025.c0831.map toRow = r106368 := rfl

def seg102400 := r102400 ++ r102406 ++ r102528 ++ r102656 ++ r102662 ++ r102784 ++ r102912 ++ r102918 ++ r103040 ++ r103168 ++ r103174 ++ r103296 ++ r103424 ++ r103430 ++ r103552 ++ r103680 ++ r103686 ++ r103808 ++ r103936 ++ r103942 ++ r104064 ++ r104192 ++ r104198 ++ r104320 ++ r104448 ++ r104454 ++ r104576 ++ r104704 ++ r104710 ++ r104832 ++ r104960

def seg104966 := r104966 ++ r105088 ++ r105216 ++ r105222 ++ r105344 ++ r105472 ++ r105478 ++ r105600 ++ r105728 ++ r105734 ++ r105856 ++ r105984 ++ r105990 ++ r106112 ++ r106240 ++ r106246 ++ r106368

theorem page25_rows : B025.arcs.map toRow = seg102400 ++ seg104966 := by
  simp only [B025.arcs, List.map_append, chunk0800_rows, chunk0801_rows, chunk0802_rows, chunk0803_rows, chunk0804_rows, chunk0805_rows, chunk0806_rows, chunk0807_rows, chunk0808_rows, chunk0809_rows, chunk0810_rows, chunk0811_rows, chunk0812_rows, chunk0813_rows, chunk0814_rows, chunk0815_rows, chunk0816_rows, chunk0817_rows, chunk0818_rows, chunk0819_rows, chunk0820_rows, chunk0821_rows, chunk0822_rows, chunk0823_rows, chunk0824_rows, chunk0825_rows, chunk0826_rows, chunk0827_rows, chunk0828_rows, chunk0829_rows, chunk0830_rows, chunk0831_rows, seg102400, seg104966, List.append_assoc]

end Zimin.F42.LabelGraph
