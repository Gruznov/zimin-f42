import Zimin.F42.BlockCatalogue.Cover

/-!
The search used for the upper coverage (`check`). With an exhausted depth reserve it returns `false`. Otherwise it
first tests (W1) at the arrival: if the flag does not agree with the set `seen` of visited ranks, the branch is
skipped with the result `true`. An arrival that passes (W1) at a rank outside the given list `A`, where the return
table is not available, gives `false`. At the ranks with `kt z > 2` the bounds (W4) and (W5) on the open roles are
kept. All other pruning is by (R1)–(R4).
-/
namespace Zimin.F42.BlockCatalogue.FastCover
open Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

abbrev History := List (ℕ × ℕ)

def openStats (z : ℕ) : History → ℕ × ℕ
  | [] => (0,0)
  | (i,d)::ds =>
    let s := openStats z ds
    if i = z then (s.1+1,s.2+d) else s

/-- (W4) and (W5) for one more open role at the rank `z`. They are tested only where `kt z > 2`; at the other ranks
every open role is kept, which can only enlarge the search. -/
def openOK (kt len : ℕ → ℕ) (hist : History) (z d : ℕ) : Bool :=
  if kt z ≤ 2 then true else
    let s := openStats z hist
    decide (s.1 + 1 ≤ kt z - 1 ∧ s.2 + d ≤ len z)

def rowsCover (t z : ℕ) (zs : List ℕ) (w : ℕ) (rs : List Row) : Bool :=
  rs.any fun r => decide (r.src = t ∧ r.dst = 3502 + z ∧ r.labels = zs ∧ (w : ℤ) ≤ r.weight)

/-- The search. Its history holds the visited ranks (`seen`), the open roles with their distances at the ranks with
`kt z > 2` (`hist`), and the total advance (`w`). -/
def visit (inA : ℕ → Bool) (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ)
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
        visit inA rt kt len cov n y tail flag seen' hist' (w + lam))

def check (A : List ℕ) (rt : ℕ → List (ℕ × List NTri)) (kt len : ℕ → ℕ)
    (t : ℕ) (rows : List Row) (fuel : ℕ) : Bool :=
  visit (A.contains ·) rt kt len (fun z zs w => rowsCover t z zs w rows) fuel t [] false [] [] 0

end Zimin.F42.BlockCatalogue.FastCover
