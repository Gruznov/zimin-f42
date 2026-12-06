import Zimin.Data.Full.B014
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r057344 := (B014.c0448.take 6).map toRow

def r057350 := (B014.c0448.drop 6).map toRow

private theorem chunk0448_rows : B014.c0448.map toRow = r057344 ++ r057350 := rfl

def r057472 := B014.c0449.map toRow

private theorem chunk0449_rows : B014.c0449.map toRow = r057472 := rfl

def r057600 := (B014.c0450.take 6).map toRow

def r057606 := (B014.c0450.drop 6).map toRow

private theorem chunk0450_rows : B014.c0450.map toRow = r057600 ++ r057606 := rfl

def r057728 := B014.c0451.map toRow

private theorem chunk0451_rows : B014.c0451.map toRow = r057728 := rfl

def r057856 := (B014.c0452.take 6).map toRow

def r057862 := (B014.c0452.drop 6).map toRow

private theorem chunk0452_rows : B014.c0452.map toRow = r057856 ++ r057862 := rfl

def r057984 := B014.c0453.map toRow

private theorem chunk0453_rows : B014.c0453.map toRow = r057984 := rfl

def r058112 := (B014.c0454.take 6).map toRow

def r058118 := (B014.c0454.drop 6).map toRow

private theorem chunk0454_rows : B014.c0454.map toRow = r058112 ++ r058118 := rfl

def r058240 := B014.c0455.map toRow

private theorem chunk0455_rows : B014.c0455.map toRow = r058240 := rfl

def r058368 := (B014.c0456.take 6).map toRow

def r058374 := (B014.c0456.drop 6).map toRow

private theorem chunk0456_rows : B014.c0456.map toRow = r058368 ++ r058374 := rfl

def r058496 := B014.c0457.map toRow

private theorem chunk0457_rows : B014.c0457.map toRow = r058496 := rfl

def r058624 := (B014.c0458.take 6).map toRow

def r058630 := (B014.c0458.drop 6).map toRow

private theorem chunk0458_rows : B014.c0458.map toRow = r058624 ++ r058630 := rfl

def r058752 := B014.c0459.map toRow

private theorem chunk0459_rows : B014.c0459.map toRow = r058752 := rfl

def r058880 := (B014.c0460.take 6).map toRow

def r058886 := (B014.c0460.drop 6).map toRow

private theorem chunk0460_rows : B014.c0460.map toRow = r058880 ++ r058886 := rfl

def r059008 := B014.c0461.map toRow

private theorem chunk0461_rows : B014.c0461.map toRow = r059008 := rfl

def r059136 := (B014.c0462.take 6).map toRow

def r059142 := (B014.c0462.drop 6).map toRow

private theorem chunk0462_rows : B014.c0462.map toRow = r059136 ++ r059142 := rfl

def r059264 := B014.c0463.map toRow

private theorem chunk0463_rows : B014.c0463.map toRow = r059264 := rfl

def r059392 := (B014.c0464.take 6).map toRow

def r059398 := (B014.c0464.drop 6).map toRow

private theorem chunk0464_rows : B014.c0464.map toRow = r059392 ++ r059398 := rfl

def r059520 := B014.c0465.map toRow

private theorem chunk0465_rows : B014.c0465.map toRow = r059520 := rfl

def r059648 := (B014.c0466.take 6).map toRow

def r059654 := (B014.c0466.drop 6).map toRow

private theorem chunk0466_rows : B014.c0466.map toRow = r059648 ++ r059654 := rfl

def r059776 := B014.c0467.map toRow

private theorem chunk0467_rows : B014.c0467.map toRow = r059776 := rfl

def r059904 := (B014.c0468.take 6).map toRow

def r059910 := (B014.c0468.drop 6).map toRow

private theorem chunk0468_rows : B014.c0468.map toRow = r059904 ++ r059910 := rfl

def r060032 := B014.c0469.map toRow

private theorem chunk0469_rows : B014.c0469.map toRow = r060032 := rfl

def r060160 := (B014.c0470.take 6).map toRow

def r060166 := (B014.c0470.drop 6).map toRow

private theorem chunk0470_rows : B014.c0470.map toRow = r060160 ++ r060166 := rfl

def r060288 := B014.c0471.map toRow

private theorem chunk0471_rows : B014.c0471.map toRow = r060288 := rfl

def r060416 := (B014.c0472.take 6).map toRow

def r060422 := (B014.c0472.drop 6).map toRow

private theorem chunk0472_rows : B014.c0472.map toRow = r060416 ++ r060422 := rfl

def r060544 := B014.c0473.map toRow

private theorem chunk0473_rows : B014.c0473.map toRow = r060544 := rfl

def r060672 := (B014.c0474.take 6).map toRow

def r060678 := (B014.c0474.drop 6).map toRow

private theorem chunk0474_rows : B014.c0474.map toRow = r060672 ++ r060678 := rfl

def r060800 := B014.c0475.map toRow

private theorem chunk0475_rows : B014.c0475.map toRow = r060800 := rfl

def r060928 := (B014.c0476.take 6).map toRow

def r060934 := (B014.c0476.drop 6).map toRow

private theorem chunk0476_rows : B014.c0476.map toRow = r060928 ++ r060934 := rfl

def r061056 := B014.c0477.map toRow

private theorem chunk0477_rows : B014.c0477.map toRow = r061056 := rfl

def r061184 := (B014.c0478.take 6).map toRow

def r061190 := (B014.c0478.drop 6).map toRow

private theorem chunk0478_rows : B014.c0478.map toRow = r061184 ++ r061190 := rfl

def r061312 := B014.c0479.map toRow

private theorem chunk0479_rows : B014.c0479.map toRow = r061312 := rfl

def seg057344 := r057344 ++ r057350 ++ r057472 ++ r057600 ++ r057606 ++ r057728 ++ r057856 ++ r057862 ++ r057984 ++ r058112 ++ r058118 ++ r058240 ++ r058368 ++ r058374 ++ r058496 ++ r058624 ++ r058630 ++ r058752 ++ r058880 ++ r058886 ++ r059008 ++ r059136 ++ r059142 ++ r059264 ++ r059392 ++ r059398 ++ r059520 ++ r059648 ++ r059654 ++ r059776 ++ r059904

def seg059910 := r059910 ++ r060032 ++ r060160 ++ r060166 ++ r060288 ++ r060416 ++ r060422 ++ r060544 ++ r060672 ++ r060678 ++ r060800 ++ r060928 ++ r060934 ++ r061056 ++ r061184 ++ r061190 ++ r061312

theorem page14_rows : B014.arcs.map toRow = seg057344 ++ seg059910 := by
  simp only [B014.arcs, List.map_append, chunk0448_rows, chunk0449_rows, chunk0450_rows, chunk0451_rows, chunk0452_rows, chunk0453_rows, chunk0454_rows, chunk0455_rows, chunk0456_rows, chunk0457_rows, chunk0458_rows, chunk0459_rows, chunk0460_rows, chunk0461_rows, chunk0462_rows, chunk0463_rows, chunk0464_rows, chunk0465_rows, chunk0466_rows, chunk0467_rows, chunk0468_rows, chunk0469_rows, chunk0470_rows, chunk0471_rows, chunk0472_rows, chunk0473_rows, chunk0474_rows, chunk0475_rows, chunk0476_rows, chunk0477_rows, chunk0478_rows, chunk0479_rows, seg057344, seg059910, List.append_assoc]

end Zimin.F42.LabelGraph
