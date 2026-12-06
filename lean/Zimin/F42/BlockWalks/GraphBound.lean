import Zimin.F42.BlockWalks.Transfer
import Zimin.GraphCheck.Complete

namespace Zimin.F42.BlockWalks
open Words

/-- The weighted graph: one arc per record of `Zimin.Data.Full.arcs`, from the proved full check. -/
abbrev weightedGraph : Certificates.Graph Zimin.Data.cut.size Zimin.Data.Full.arcs.length Zimin.Data.d0.price.size :=
  Zimin.Bridge.graph (Zimin.Bridge.shape_of_check Zimin.GraphCheck.Complete.summary.accepted)

/-- Corollary 5.3 for the weighted graph: a realization of `G` in it, the bounds on `κ`, `Lam`, `g`, `tl` and the length
bound `28` of the `Z₃`-free words (`h28`) bound every `Z₄`-free binary word by `18614`. -/
theorem length_le_18614 {κ : Word → ℕ} {Lam : Word × Option Word × (Word → Prop) → ℕ} {g tl : Word → ℕ}
    (R : Realizes κ Lam g tl weightedGraph Zimin.NumericalPremises.start Zimin.NumericalPremises.finish)
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z)
    (hLam : ∀ x ω, IsBlockWalk κ x ω → advance ω ≤ Lam (key x ω))
    (hg : ∀ z, FactorMinimal3 z → ∀ B, Boundary3 B → ShortestSuffix3 B z → B.length - z.length + 1 ≤ g z)
    (ht : ∀ z, FactorMinimal3 z → ∀ u, Free 3 u → z.tail <+: u → u.length ≤ tl z)
    (h28 : ∀ w : Word, Free 3 w → w.length ≤ 28) :
    ∀ W : Word, Free 4 W → W.length ≤ 18614 := by
  intro W hW
  have h := length_le_of_realizes R hκ hLam hg ht (V := 18614)
    (fun es hes => Zimin.GraphCheck.Complete.upper hes) h28 W hW
  omega

end Zimin.F42.BlockWalks
