import Zimin.F42.BlockWalks.GraphBound
import Zimin.F42.LabelGraph.Concrete

/-! The numerical bound of the weighted graph at the graph and vertices supplied by `LabelGraph`. -/

namespace Zimin.F42.BlockCatalogue
open Zimin.Words Zimin.F42.LabelGraph

theorem weightedGraph_identity : LabelGraph.weightedGraph = BlockWalks.weightedGraph := rfl

/-- The weight used by the transfer is the signed field on the stored arc. -/
theorem weightedGraph_weight (i : Fin Zimin.Data.Full.arcs.length) :
    BlockWalks.weightedGraph.weight i = (Zimin.Data.Full.arcs.get i).weight := rfl

theorem weightedGraph_endpoints :
    vtx .start = Zimin.NumericalPremises.start ∧ vtx .finish = Zimin.NumericalPremises.finish :=
  ⟨rfl, rfl⟩

theorem weightedGraph_upper (es : List (Fin Zimin.Data.Full.arcs.length))
    (hv : LabelGraph.weightedGraph.Valid (vtx .start) (vtx .finish) es) :
    (es.map LabelGraph.weightedGraph.weight).sum ≤ (18614 : ℤ) :=
  Zimin.GraphCheck.Complete.upper hv

end Zimin.F42.BlockCatalogue
