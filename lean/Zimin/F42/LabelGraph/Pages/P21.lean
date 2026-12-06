import Zimin.Data.Full.B021
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r086016 := (B021.c0672.take 6).map toRow

def r086022 := (B021.c0672.drop 6).map toRow

private theorem chunk0672_rows : B021.c0672.map toRow = r086016 ++ r086022 := rfl

def r086144 := B021.c0673.map toRow

private theorem chunk0673_rows : B021.c0673.map toRow = r086144 := rfl

def r086272 := (B021.c0674.take 6).map toRow

def r086278 := (B021.c0674.drop 6).map toRow

private theorem chunk0674_rows : B021.c0674.map toRow = r086272 ++ r086278 := rfl

def r086400 := B021.c0675.map toRow

private theorem chunk0675_rows : B021.c0675.map toRow = r086400 := rfl

def r086528 := (B021.c0676.take 6).map toRow

def r086534 := (B021.c0676.drop 6).map toRow

private theorem chunk0676_rows : B021.c0676.map toRow = r086528 ++ r086534 := rfl

def r086656 := B021.c0677.map toRow

private theorem chunk0677_rows : B021.c0677.map toRow = r086656 := rfl

def r086784 := (B021.c0678.take 6).map toRow

def r086790 := (B021.c0678.drop 6).map toRow

private theorem chunk0678_rows : B021.c0678.map toRow = r086784 ++ r086790 := rfl

def r086912 := B021.c0679.map toRow

private theorem chunk0679_rows : B021.c0679.map toRow = r086912 := rfl

def r087040 := (B021.c0680.take 6).map toRow

def r087046 := (B021.c0680.drop 6).map toRow

private theorem chunk0680_rows : B021.c0680.map toRow = r087040 ++ r087046 := rfl

def r087168 := B021.c0681.map toRow

private theorem chunk0681_rows : B021.c0681.map toRow = r087168 := rfl

def r087296 := (B021.c0682.take 6).map toRow

def r087302 := (B021.c0682.drop 6).map toRow

private theorem chunk0682_rows : B021.c0682.map toRow = r087296 ++ r087302 := rfl

def r087424 := B021.c0683.map toRow

private theorem chunk0683_rows : B021.c0683.map toRow = r087424 := rfl

def r087552 := (B021.c0684.take 6).map toRow

def r087558 := (B021.c0684.drop 6).map toRow

private theorem chunk0684_rows : B021.c0684.map toRow = r087552 ++ r087558 := rfl

def r087680 := B021.c0685.map toRow

private theorem chunk0685_rows : B021.c0685.map toRow = r087680 := rfl

def r087808 := (B021.c0686.take 6).map toRow

def r087814 := (B021.c0686.drop 6).map toRow

private theorem chunk0686_rows : B021.c0686.map toRow = r087808 ++ r087814 := rfl

def r087936 := B021.c0687.map toRow

private theorem chunk0687_rows : B021.c0687.map toRow = r087936 := rfl

def r088064 := (B021.c0688.take 6).map toRow

def r088070 := (B021.c0688.drop 6).map toRow

private theorem chunk0688_rows : B021.c0688.map toRow = r088064 ++ r088070 := rfl

def r088192 := B021.c0689.map toRow

private theorem chunk0689_rows : B021.c0689.map toRow = r088192 := rfl

def r088320 := (B021.c0690.take 6).map toRow

def r088326 := (B021.c0690.drop 6).map toRow

private theorem chunk0690_rows : B021.c0690.map toRow = r088320 ++ r088326 := rfl

def r088448 := B021.c0691.map toRow

private theorem chunk0691_rows : B021.c0691.map toRow = r088448 := rfl

def r088576 := (B021.c0692.take 6).map toRow

def r088582 := (B021.c0692.drop 6).map toRow

private theorem chunk0692_rows : B021.c0692.map toRow = r088576 ++ r088582 := rfl

def r088704 := B021.c0693.map toRow

private theorem chunk0693_rows : B021.c0693.map toRow = r088704 := rfl

def r088832 := (B021.c0694.take 6).map toRow

def r088838 := (B021.c0694.drop 6).map toRow

private theorem chunk0694_rows : B021.c0694.map toRow = r088832 ++ r088838 := rfl

def r088960 := B021.c0695.map toRow

private theorem chunk0695_rows : B021.c0695.map toRow = r088960 := rfl

def r089088 := (B021.c0696.take 6).map toRow

def r089094 := (B021.c0696.drop 6).map toRow

private theorem chunk0696_rows : B021.c0696.map toRow = r089088 ++ r089094 := rfl

def r089216 := B021.c0697.map toRow

private theorem chunk0697_rows : B021.c0697.map toRow = r089216 := rfl

def r089344 := (B021.c0698.take 6).map toRow

def r089350 := (B021.c0698.drop 6).map toRow

private theorem chunk0698_rows : B021.c0698.map toRow = r089344 ++ r089350 := rfl

def r089472 := B021.c0699.map toRow

private theorem chunk0699_rows : B021.c0699.map toRow = r089472 := rfl

def r089600 := (B021.c0700.take 6).map toRow

def r089606 := (B021.c0700.drop 6).map toRow

private theorem chunk0700_rows : B021.c0700.map toRow = r089600 ++ r089606 := rfl

def r089728 := B021.c0701.map toRow

private theorem chunk0701_rows : B021.c0701.map toRow = r089728 := rfl

def r089856 := (B021.c0702.take 6).map toRow

def r089862 := (B021.c0702.drop 6).map toRow

private theorem chunk0702_rows : B021.c0702.map toRow = r089856 ++ r089862 := rfl

def r089984 := B021.c0703.map toRow

private theorem chunk0703_rows : B021.c0703.map toRow = r089984 := rfl

def seg086016 := r086016 ++ r086022 ++ r086144 ++ r086272 ++ r086278 ++ r086400 ++ r086528 ++ r086534 ++ r086656 ++ r086784 ++ r086790 ++ r086912 ++ r087040 ++ r087046 ++ r087168 ++ r087296 ++ r087302 ++ r087424 ++ r087552 ++ r087558 ++ r087680 ++ r087808 ++ r087814 ++ r087936 ++ r088064 ++ r088070 ++ r088192 ++ r088320 ++ r088326 ++ r088448 ++ r088576

def seg088582 := r088582 ++ r088704 ++ r088832 ++ r088838 ++ r088960 ++ r089088 ++ r089094 ++ r089216 ++ r089344 ++ r089350 ++ r089472 ++ r089600 ++ r089606 ++ r089728 ++ r089856 ++ r089862 ++ r089984

theorem page21_rows : B021.arcs.map toRow = seg086016 ++ seg088582 := by
  simp only [B021.arcs, List.map_append, chunk0672_rows, chunk0673_rows, chunk0674_rows, chunk0675_rows, chunk0676_rows, chunk0677_rows, chunk0678_rows, chunk0679_rows, chunk0680_rows, chunk0681_rows, chunk0682_rows, chunk0683_rows, chunk0684_rows, chunk0685_rows, chunk0686_rows, chunk0687_rows, chunk0688_rows, chunk0689_rows, chunk0690_rows, chunk0691_rows, chunk0692_rows, chunk0693_rows, chunk0694_rows, chunk0695_rows, chunk0696_rows, chunk0697_rows, chunk0698_rows, chunk0699_rows, chunk0700_rows, chunk0701_rows, chunk0702_rows, chunk0703_rows, seg086016, seg088582, List.append_assoc]

end Zimin.F42.LabelGraph
