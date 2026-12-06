import Zimin.F42.Z3Prefix.Upto2048
import Zimin.F42.Z3Prefix.Checks.P08H0
import Zimin.F42.Z3Prefix.Checks.P08H1
import Zimin.F42.Z3Prefix.Checks.P09H0
import Zimin.F42.Z3Prefix.Checks.P09H1
import Zimin.F42.Z3Prefix.Checks.P10H0
import Zimin.F42.Z3Prefix.Checks.P10H1
import Zimin.F42.Z3Prefix.Checks.P11H0
import Zimin.F42.Z3Prefix.Checks.P11H1
import Zimin.F42.Z3Prefix.Checks.P12H0
import Zimin.F42.Z3Prefix.Checks.P12H1
import Zimin.F42.Z3Prefix.Checks.P13H0
import Zimin.F42.Z3Prefix.Checks.P13H1

/-!
# Z3Prefix — checkpoint K = 3584 (segment S3: pages 8–13)

`node` on the IDs 2048 … 3583 is glued from the 12 half-page check modules of S3
(`good_trans` over adjacent intervals) and the previous checkpoint `Upto2048`.

Exact coverage of 0 … 3583 is the type of `nodes_below`, proved by the kernel.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Upto3584
open Words Z3Core Z3Table Z3Prefix

/-- `node` on the IDs 2048 … 3583 of segment S3. -/
theorem segment : Good rowsP tailsP 2048 3584 :=
    good_trans (Upto1024.good_of_checks 2048 128 Checks.P08H0.half_checked) <|
    good_trans (Upto1024.good_of_checks 2176 128 Checks.P08H1.half_checked) <|
    good_trans (Upto1024.good_of_checks 2304 128 Checks.P09H0.half_checked) <|
    good_trans (Upto1024.good_of_checks 2432 128 Checks.P09H1.half_checked) <|
    good_trans (Upto1024.good_of_checks 2560 128 Checks.P10H0.half_checked) <|
    good_trans (Upto1024.good_of_checks 2688 128 Checks.P10H1.half_checked) <|
    good_trans (Upto1024.good_of_checks 2816 128 Checks.P11H0.half_checked) <|
    good_trans (Upto1024.good_of_checks 2944 128 Checks.P11H1.half_checked) <|
    good_trans (Upto1024.good_of_checks 3072 128 Checks.P12H0.half_checked) <|
    good_trans (Upto1024.good_of_checks 3200 128 Checks.P12H1.half_checked) <|
    good_trans (Upto1024.good_of_checks 3328 128 Checks.P13H0.half_checked) <|
    (Upto1024.good_of_checks 3456 128 Checks.P13H1.half_checked)
theorem good : Good rowsP tailsP 0 3584 := good_trans Upto2048.good segment
theorem nodes_below : ∀ i : Fin 77381, i.val < 3584 → node rowsP tailsP i = true := good_nodes good
theorem free_below : ∀ i : Fin 77381, i.val < 3584 → Words.Free 3 (rowsP i).word :=
  nodes_free_below 3584 nodes_below
theorem pages_free_upto : ∀ p : Fin 14, p.val < 3584 / 256 → ∀ o : Fin 256, Words.Free 3 ((pageAt p).get o).row.word := by
  intro p hp o
  have hlt : 256 * p.val + o.val < 3584 := by have := o.isLt; omega
  have h := free_below ⟨256 * p.val + o.val, Upto1024.addr_lt p o⟩ hlt
  have e : rowsP ⟨256 * p.val + o.val, Upto1024.addr_lt p o⟩ = ((pageAt p).get o).row :=
    congrArg Entry.row (Upto1024.getP_addr p o)
  rw [e] at h
  exact h
end Zimin.F42.Z3Prefix.Upto3584
