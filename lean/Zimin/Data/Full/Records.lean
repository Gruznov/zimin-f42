import Zimin.Data.Full.B000
import Zimin.Data.Full.B001
import Zimin.Data.Full.B002
import Zimin.Data.Full.B003
import Zimin.Data.Full.B004
import Zimin.Data.Full.B005
import Zimin.Data.Full.B006
import Zimin.Data.Full.B007
import Zimin.Data.Full.B008
import Zimin.Data.Full.B009
import Zimin.Data.Full.B010
import Zimin.Data.Full.B011
import Zimin.Data.Full.B012
import Zimin.Data.Full.B013
import Zimin.Data.Full.B014
import Zimin.Data.Full.B015
import Zimin.Data.Full.B016
import Zimin.Data.Full.B017
import Zimin.Data.Full.B018
import Zimin.Data.Full.B019
import Zimin.Data.Full.B020
import Zimin.Data.Full.B021
import Zimin.Data.Full.B022
import Zimin.Data.Full.B023
import Zimin.Data.Full.B024
import Zimin.Data.Full.B025
import Zimin.Data.Full.B026
import Zimin.Data.Full.B027
import Zimin.Data.Full.B028
import Zimin.Data.Full.B029
import Zimin.Data.Full.B030
import Zimin.Data.Full.B031
import Zimin.Data.Full.B032
import Zimin.Data.Full.B033
import Zimin.Data.Full.B034
import Zimin.NumericalPremises

namespace Zimin.Data.Full
open Zimin.Checker Zimin.Bridge Zimin.Chunking
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def arcs : List Arc := (((((B000.arcs ++ B001.arcs) ++ (B002.arcs ++ B003.arcs)) ++ ((B004.arcs ++ B005.arcs) ++ (B006.arcs ++ B007.arcs))) ++ (((B008.arcs ++ B009.arcs) ++ (B010.arcs ++ B011.arcs)) ++ ((B012.arcs ++ B013.arcs) ++ (B014.arcs ++ (B015.arcs ++ B016.arcs))))) ++ ((((B017.arcs ++ B018.arcs) ++ (B019.arcs ++ B020.arcs)) ++ ((B021.arcs ++ B022.arcs) ++ (B023.arcs ++ (B024.arcs ++ B025.arcs)))) ++ (((B026.arcs ++ B027.arcs) ++ (B028.arcs ++ B029.arcs)) ++ ((B030.arcs ++ B031.arcs) ++ (B032.arcs ++ (B033.arcs ++ B034.arcs))))))
theorem ids : arcs.map Arc.id = List.range 139834 := by
  rw [List.range_eq_range']
  unfold arcs
  exact ids_append (ids_append (ids_append (ids_append (ids_append (B000.ids) (B001.ids)) (ids_append (B002.ids) (B003.ids))) (ids_append (ids_append (B004.ids) (B005.ids)) (ids_append (B006.ids) (B007.ids)))) (ids_append (ids_append (ids_append (B008.ids) (B009.ids)) (ids_append (B010.ids) (B011.ids))) (ids_append (ids_append (B012.ids) (B013.ids)) (ids_append (B014.ids) (ids_append (B015.ids) (B016.ids)))))) (ids_append (ids_append (ids_append (ids_append (B017.ids) (B018.ids)) (ids_append (B019.ids) (B020.ids))) (ids_append (ids_append (B021.ids) (B022.ids)) (ids_append (B023.ids) (ids_append (B024.ids) (B025.ids))))) (ids_append (ids_append (ids_append (B026.ids) (B027.ids)) (ids_append (B028.ids) (B029.ids))) (ids_append (ids_append (B030.ids) (B031.ids)) (ids_append (B032.ids) (ids_append (B033.ids) (B034.ids))))))
theorem length_eq : arcs.length = 139834 := by
  have h := congrArg List.length ids
  simpa using h
theorem no_duplicate_ids : (arcs.map Arc.id).Nodup := by
  rw [ids]
  exact List.nodup_range
def first : Fin arcs.length := ⟨0, by rw [length_eq]; decide⟩
theorem mandatory : arcs.get first = Zimin.NumericalPremises.mandatoryArc := rfl
end Zimin.Data.Full
