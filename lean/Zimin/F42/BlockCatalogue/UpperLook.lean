import Zimin.F42.BlockCatalogue.UpperFast

namespace Zimin.F42.BlockCatalogue.FastCover
open Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

/-- Inspect the first queued triple to each rank. -/
def future (seen : List ℕ) : NQueue → List ℕ → Bool
  | [], _ => true
  | ((_,z,_),f)::q, read =>
    if read.contains z then future seen q read else
      (seen.contains z == f) && future seen q (z::read)

/-- The search with the test `future` of the pending queue. Its history holds the visited ranks (`seen`), the open roles
with their distances at the ranks with `kt z > 2` (`hist`), and the total advance (`w`). -/
def visitAhead (inA : ℕ → Bool) (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ)
    (cov : ℕ → List ℕ → ℕ → Bool) :
    ℕ → ℕ → NQueue → Bool → List ℕ → History → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, z, rho, f, seen, hist, w =>
    if (seen.contains z) != f then true else
    inA z && ((nCands rt kt z rho f).all fun s =>
      let keep := match s.role with
        | .final => true
        | .opn d => openOK kt len hist z d
      if !keep then true else
      let seen' := insSet z seen
      match s.sigma with
      | [] => cov z seen' w
      | ((_, y, lam), flag)::tail =>
        let hist' := match s.role with
          | .final => hist
          | .opn d => if kt z ≤ 2 then hist else (z,d)::hist
        if future seen' s.sigma [] then
          visitAhead inA rt kt len cov n y tail flag seen' hist' (w + lam)
        else true)

def checkAhead (A : List ℕ) (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ)
    (t : ℕ) (rows : List Row) (fuel : ℕ) : Bool :=
  visitAhead (A.contains ·) rt kt len (fun z zs w => rowsCover t z zs w rows) fuel t [] false [] [] 0

end Zimin.F42.BlockCatalogue.FastCover
