import Zimin.GraphCheck.Composition
import Zimin.GraphCheck.K1088
import Zimin.GraphCheck.K1089
import Zimin.GraphCheck.K1090
import Zimin.GraphCheck.K1091
import Zimin.GraphCheck.K1092

namespace Zimin.GraphCheck.A034
open Zimin.Checker Zimin.Bridge Zimin.Chunking Zimin.Data Zimin.Data.Full
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem summary : Summary B034.arcs 0 0 := by
  exact (Summary.append (Zimin.GraphCheck.K1088.arcs ++ Zimin.GraphCheck.K1089.arcs) (Zimin.GraphCheck.K1090.arcs ++ (Zimin.GraphCheck.K1091.arcs ++ Zimin.GraphCheck.K1092.arcs)) (Summary.append Zimin.GraphCheck.K1088.arcs Zimin.GraphCheck.K1089.arcs (show Summary Zimin.GraphCheck.K1088.arcs 0 0 from ⟨Zimin.GraphCheck.K1088.accepted, Zimin.GraphCheck.K1088.omission0, Zimin.GraphCheck.K1088.omission1⟩) (show Summary Zimin.GraphCheck.K1089.arcs 0 0 from ⟨Zimin.GraphCheck.K1089.accepted, Zimin.GraphCheck.K1089.omission0, Zimin.GraphCheck.K1089.omission1⟩)) (Summary.append Zimin.GraphCheck.K1090.arcs (Zimin.GraphCheck.K1091.arcs ++ Zimin.GraphCheck.K1092.arcs) (show Summary Zimin.GraphCheck.K1090.arcs 0 0 from ⟨Zimin.GraphCheck.K1090.accepted, Zimin.GraphCheck.K1090.omission0, Zimin.GraphCheck.K1090.omission1⟩) (Summary.append Zimin.GraphCheck.K1091.arcs Zimin.GraphCheck.K1092.arcs (show Summary Zimin.GraphCheck.K1091.arcs 0 0 from ⟨Zimin.GraphCheck.K1091.accepted, Zimin.GraphCheck.K1091.omission0, Zimin.GraphCheck.K1091.omission1⟩) (show Summary Zimin.GraphCheck.K1092.arcs 0 0 from ⟨Zimin.GraphCheck.K1092.accepted, Zimin.GraphCheck.K1092.omission0, Zimin.GraphCheck.K1092.omission1⟩))))
end Zimin.GraphCheck.A034
