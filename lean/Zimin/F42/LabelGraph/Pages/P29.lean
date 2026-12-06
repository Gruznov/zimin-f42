import Zimin.Data.Full.B029
import Zimin.F42.LabelGraph.Basic

/-! Each equality compares original data in Lean. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelGraph
open Zimin.Data.Full

def r118784 := (B029.c0928.take 6).map toRow

def r118790 := (B029.c0928.drop 6).map toRow

private theorem chunk0928_rows : B029.c0928.map toRow = r118784 ++ r118790 := rfl

def r118912 := B029.c0929.map toRow

private theorem chunk0929_rows : B029.c0929.map toRow = r118912 := rfl

def r119040 := (B029.c0930.take 6).map toRow

def r119046 := (B029.c0930.drop 6).map toRow

private theorem chunk0930_rows : B029.c0930.map toRow = r119040 ++ r119046 := rfl

def r119168 := B029.c0931.map toRow

private theorem chunk0931_rows : B029.c0931.map toRow = r119168 := rfl

def r119296 := (B029.c0932.take 6).map toRow

def r119302 := (B029.c0932.drop 6).map toRow

private theorem chunk0932_rows : B029.c0932.map toRow = r119296 ++ r119302 := rfl

def r119424 := B029.c0933.map toRow

private theorem chunk0933_rows : B029.c0933.map toRow = r119424 := rfl

def r119552 := (B029.c0934.take 6).map toRow

def r119558 := (B029.c0934.drop 6).map toRow

private theorem chunk0934_rows : B029.c0934.map toRow = r119552 ++ r119558 := rfl

def r119680 := B029.c0935.map toRow

private theorem chunk0935_rows : B029.c0935.map toRow = r119680 := rfl

def r119808 := (B029.c0936.take 6).map toRow

def r119814 := (B029.c0936.drop 6).map toRow

private theorem chunk0936_rows : B029.c0936.map toRow = r119808 ++ r119814 := rfl

def r119936 := B029.c0937.map toRow

private theorem chunk0937_rows : B029.c0937.map toRow = r119936 := rfl

def r120064 := (B029.c0938.take 6).map toRow

def r120070 := (B029.c0938.drop 6).map toRow

private theorem chunk0938_rows : B029.c0938.map toRow = r120064 ++ r120070 := rfl

def r120192 := B029.c0939.map toRow

private theorem chunk0939_rows : B029.c0939.map toRow = r120192 := rfl

def r120320 := (B029.c0940.take 6).map toRow

def r120326 := (B029.c0940.drop 6).map toRow

private theorem chunk0940_rows : B029.c0940.map toRow = r120320 ++ r120326 := rfl

def r120448 := B029.c0941.map toRow

private theorem chunk0941_rows : B029.c0941.map toRow = r120448 := rfl

def r120576 := (B029.c0942.take 6).map toRow

def r120582 := (B029.c0942.drop 6).map toRow

private theorem chunk0942_rows : B029.c0942.map toRow = r120576 ++ r120582 := rfl

def r120704 := B029.c0943.map toRow

private theorem chunk0943_rows : B029.c0943.map toRow = r120704 := rfl

def r120832 := (B029.c0944.take 6).map toRow

def r120838 := (B029.c0944.drop 6).map toRow

private theorem chunk0944_rows : B029.c0944.map toRow = r120832 ++ r120838 := rfl

def r120960 := B029.c0945.map toRow

private theorem chunk0945_rows : B029.c0945.map toRow = r120960 := rfl

def r121088 := (B029.c0946.take 6).map toRow

def r121094 := (B029.c0946.drop 6).map toRow

private theorem chunk0946_rows : B029.c0946.map toRow = r121088 ++ r121094 := rfl

def r121216 := B029.c0947.map toRow

private theorem chunk0947_rows : B029.c0947.map toRow = r121216 := rfl

def r121344 := (B029.c0948.take 6).map toRow

def r121350 := (B029.c0948.drop 6).map toRow

private theorem chunk0948_rows : B029.c0948.map toRow = r121344 ++ r121350 := rfl

def r121472 := B029.c0949.map toRow

private theorem chunk0949_rows : B029.c0949.map toRow = r121472 := rfl

def r121600 := (B029.c0950.take 6).map toRow

def r121606 := (B029.c0950.drop 6).map toRow

private theorem chunk0950_rows : B029.c0950.map toRow = r121600 ++ r121606 := rfl

def r121728 := B029.c0951.map toRow

private theorem chunk0951_rows : B029.c0951.map toRow = r121728 := rfl

def r121856 := (B029.c0952.take 6).map toRow

def r121862 := (B029.c0952.drop 6).map toRow

private theorem chunk0952_rows : B029.c0952.map toRow = r121856 ++ r121862 := rfl

def r121984 := B029.c0953.map toRow

private theorem chunk0953_rows : B029.c0953.map toRow = r121984 := rfl

def r122112 := (B029.c0954.take 6).map toRow

def r122118 := (B029.c0954.drop 6).map toRow

private theorem chunk0954_rows : B029.c0954.map toRow = r122112 ++ r122118 := rfl

def r122240 := B029.c0955.map toRow

private theorem chunk0955_rows : B029.c0955.map toRow = r122240 := rfl

def r122368 := (B029.c0956.take 6).map toRow

def r122374 := (B029.c0956.drop 6).map toRow

private theorem chunk0956_rows : B029.c0956.map toRow = r122368 ++ r122374 := rfl

def r122496 := B029.c0957.map toRow

private theorem chunk0957_rows : B029.c0957.map toRow = r122496 := rfl

def r122624 := (B029.c0958.take 6).map toRow

def r122630 := (B029.c0958.drop 6).map toRow

private theorem chunk0958_rows : B029.c0958.map toRow = r122624 ++ r122630 := rfl

def r122752 := B029.c0959.map toRow

private theorem chunk0959_rows : B029.c0959.map toRow = r122752 := rfl

def seg118784 := r118784 ++ r118790 ++ r118912 ++ r119040 ++ r119046 ++ r119168 ++ r119296 ++ r119302 ++ r119424 ++ r119552 ++ r119558 ++ r119680 ++ r119808 ++ r119814 ++ r119936 ++ r120064 ++ r120070 ++ r120192 ++ r120320 ++ r120326 ++ r120448 ++ r120576 ++ r120582 ++ r120704 ++ r120832 ++ r120838 ++ r120960 ++ r121088 ++ r121094 ++ r121216 ++ r121344

def seg121350 := r121350 ++ r121472 ++ r121600 ++ r121606 ++ r121728 ++ r121856 ++ r121862 ++ r121984 ++ r122112 ++ r122118 ++ r122240 ++ r122368 ++ r122374 ++ r122496 ++ r122624 ++ r122630 ++ r122752

theorem page29_rows : B029.arcs.map toRow = seg118784 ++ seg121350 := by
  simp only [B029.arcs, List.map_append, chunk0928_rows, chunk0929_rows, chunk0930_rows, chunk0931_rows, chunk0932_rows, chunk0933_rows, chunk0934_rows, chunk0935_rows, chunk0936_rows, chunk0937_rows, chunk0938_rows, chunk0939_rows, chunk0940_rows, chunk0941_rows, chunk0942_rows, chunk0943_rows, chunk0944_rows, chunk0945_rows, chunk0946_rows, chunk0947_rows, chunk0948_rows, chunk0949_rows, chunk0950_rows, chunk0951_rows, chunk0952_rows, chunk0953_rows, chunk0954_rows, chunk0955_rows, chunk0956_rows, chunk0957_rows, chunk0958_rows, chunk0959_rows, seg118784, seg121350, List.append_assoc]

end Zimin.F42.LabelGraph
