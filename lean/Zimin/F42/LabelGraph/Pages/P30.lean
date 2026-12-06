import Zimin.Data.Full.B030
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r122880 := (B030.c0960.take 6).map toRow

def r122886 := (B030.c0960.drop 6).map toRow

private theorem chunk0960_rows : B030.c0960.map toRow = r122880 ++ r122886 := rfl

def r123008 := B030.c0961.map toRow

private theorem chunk0961_rows : B030.c0961.map toRow = r123008 := rfl

def r123136 := (B030.c0962.take 6).map toRow

def r123142 := (B030.c0962.drop 6).map toRow

private theorem chunk0962_rows : B030.c0962.map toRow = r123136 ++ r123142 := rfl

def r123264 := B030.c0963.map toRow

private theorem chunk0963_rows : B030.c0963.map toRow = r123264 := rfl

def r123392 := (B030.c0964.take 6).map toRow

def r123398 := (B030.c0964.drop 6).map toRow

private theorem chunk0964_rows : B030.c0964.map toRow = r123392 ++ r123398 := rfl

def r123520 := B030.c0965.map toRow

private theorem chunk0965_rows : B030.c0965.map toRow = r123520 := rfl

def r123648 := (B030.c0966.take 6).map toRow

def r123654 := (B030.c0966.drop 6).map toRow

private theorem chunk0966_rows : B030.c0966.map toRow = r123648 ++ r123654 := rfl

def r123776 := B030.c0967.map toRow

private theorem chunk0967_rows : B030.c0967.map toRow = r123776 := rfl

def r123904 := (B030.c0968.take 6).map toRow

def r123910 := (B030.c0968.drop 6).map toRow

private theorem chunk0968_rows : B030.c0968.map toRow = r123904 ++ r123910 := rfl

def r124032 := B030.c0969.map toRow

private theorem chunk0969_rows : B030.c0969.map toRow = r124032 := rfl

def r124160 := (B030.c0970.take 6).map toRow

def r124166 := (B030.c0970.drop 6).map toRow

private theorem chunk0970_rows : B030.c0970.map toRow = r124160 ++ r124166 := rfl

def r124288 := B030.c0971.map toRow

private theorem chunk0971_rows : B030.c0971.map toRow = r124288 := rfl

def r124416 := (B030.c0972.take 6).map toRow

def r124422 := (B030.c0972.drop 6).map toRow

private theorem chunk0972_rows : B030.c0972.map toRow = r124416 ++ r124422 := rfl

def r124544 := B030.c0973.map toRow

private theorem chunk0973_rows : B030.c0973.map toRow = r124544 := rfl

def r124672 := (B030.c0974.take 6).map toRow

def r124678 := (B030.c0974.drop 6).map toRow

private theorem chunk0974_rows : B030.c0974.map toRow = r124672 ++ r124678 := rfl

def r124800 := B030.c0975.map toRow

private theorem chunk0975_rows : B030.c0975.map toRow = r124800 := rfl

def r124928 := (B030.c0976.take 6).map toRow

def r124934 := (B030.c0976.drop 6).map toRow

private theorem chunk0976_rows : B030.c0976.map toRow = r124928 ++ r124934 := rfl

def r125056 := B030.c0977.map toRow

private theorem chunk0977_rows : B030.c0977.map toRow = r125056 := rfl

def r125184 := (B030.c0978.take 6).map toRow

def r125190 := (B030.c0978.drop 6).map toRow

private theorem chunk0978_rows : B030.c0978.map toRow = r125184 ++ r125190 := rfl

def r125312 := B030.c0979.map toRow

private theorem chunk0979_rows : B030.c0979.map toRow = r125312 := rfl

def r125440 := (B030.c0980.take 6).map toRow

def r125446 := (B030.c0980.drop 6).map toRow

private theorem chunk0980_rows : B030.c0980.map toRow = r125440 ++ r125446 := rfl

def r125568 := B030.c0981.map toRow

private theorem chunk0981_rows : B030.c0981.map toRow = r125568 := rfl

def r125696 := (B030.c0982.take 6).map toRow

def r125702 := (B030.c0982.drop 6).map toRow

private theorem chunk0982_rows : B030.c0982.map toRow = r125696 ++ r125702 := rfl

def r125824 := B030.c0983.map toRow

private theorem chunk0983_rows : B030.c0983.map toRow = r125824 := rfl

def r125952 := (B030.c0984.take 6).map toRow

def r125958 := (B030.c0984.drop 6).map toRow

private theorem chunk0984_rows : B030.c0984.map toRow = r125952 ++ r125958 := rfl

def r126080 := B030.c0985.map toRow

private theorem chunk0985_rows : B030.c0985.map toRow = r126080 := rfl

def r126208 := (B030.c0986.take 6).map toRow

def r126214 := (B030.c0986.drop 6).map toRow

private theorem chunk0986_rows : B030.c0986.map toRow = r126208 ++ r126214 := rfl

def r126336 := B030.c0987.map toRow

private theorem chunk0987_rows : B030.c0987.map toRow = r126336 := rfl

def r126464 := (B030.c0988.take 6).map toRow

def r126470 := (B030.c0988.drop 6).map toRow

private theorem chunk0988_rows : B030.c0988.map toRow = r126464 ++ r126470 := rfl

def r126592 := B030.c0989.map toRow

private theorem chunk0989_rows : B030.c0989.map toRow = r126592 := rfl

def r126720 := (B030.c0990.take 6).map toRow

def r126726 := (B030.c0990.drop 6).map toRow

private theorem chunk0990_rows : B030.c0990.map toRow = r126720 ++ r126726 := rfl

def r126848 := B030.c0991.map toRow

private theorem chunk0991_rows : B030.c0991.map toRow = r126848 := rfl

def seg122880 := r122880 ++ r122886 ++ r123008 ++ r123136 ++ r123142 ++ r123264 ++ r123392 ++ r123398 ++ r123520 ++ r123648 ++ r123654 ++ r123776 ++ r123904 ++ r123910 ++ r124032 ++ r124160 ++ r124166 ++ r124288 ++ r124416 ++ r124422 ++ r124544 ++ r124672 ++ r124678 ++ r124800 ++ r124928 ++ r124934 ++ r125056 ++ r125184 ++ r125190 ++ r125312 ++ r125440

def seg125446 := r125446 ++ r125568 ++ r125696 ++ r125702 ++ r125824 ++ r125952 ++ r125958 ++ r126080 ++ r126208 ++ r126214 ++ r126336 ++ r126464 ++ r126470 ++ r126592 ++ r126720 ++ r126726 ++ r126848

theorem page30_rows : B030.arcs.map toRow = seg122880 ++ seg125446 := by
  simp only [B030.arcs, List.map_append, chunk0960_rows, chunk0961_rows, chunk0962_rows, chunk0963_rows, chunk0964_rows, chunk0965_rows, chunk0966_rows, chunk0967_rows, chunk0968_rows, chunk0969_rows, chunk0970_rows, chunk0971_rows, chunk0972_rows, chunk0973_rows, chunk0974_rows, chunk0975_rows, chunk0976_rows, chunk0977_rows, chunk0978_rows, chunk0979_rows, chunk0980_rows, chunk0981_rows, chunk0982_rows, chunk0983_rows, chunk0984_rows, chunk0985_rows, chunk0986_rows, chunk0987_rows, chunk0988_rows, chunk0989_rows, chunk0990_rows, chunk0991_rows, seg122880, seg125446, List.append_assoc]

end Zimin.F42.LabelGraph
