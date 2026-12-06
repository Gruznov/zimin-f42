import Zimin.Data.Full.B006
import Zimin.Data.Tables

namespace Zimin.GraphCheck.K0207
open Zimin.Checker Zimin.Bridge Zimin.Chunking Zimin.Data Zimin.Data.Full
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev arcs := B006.c0207
theorem local_ok : arcs.all (fun e => decide (ArcOK d0 d1 cut e)) = true := by decide
theorem omission0 : (arcs.map (Zimin.Bridge.omission d0)).sum = 19 := by decide
theorem omission1 : (arcs.map (Zimin.Bridge.omission d1)).sum = 171232818 := by decide
theorem accepted : check d0 d1 cut arcs = true := by
  simp only [check, tables_ok, Bool.true_and, local_ok]
end Zimin.GraphCheck.K0207
