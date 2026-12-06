import Zimin.F42.LabelTables.RFamily.R00
import Zimin.F42.LabelTables.RFamily.R01
import Zimin.F42.LabelTables.RFamily.R02
import Zimin.F42.LabelTables.RFamily.R03
import Zimin.F42.LabelTables.RFamily.R04
import Zimin.F42.LabelTables.RFamily.R05
import Zimin.F42.LabelTables.RFamily.R06
import Zimin.F42.LabelTables.RFamily.R07
import Zimin.F42.LabelTables.RFamily.R08
import Zimin.F42.LabelTables.RFamily.R09
import Zimin.F42.LabelTables.RFamily.R10
import Zimin.F42.LabelTables.RFamily.R11
import Zimin.F42.LabelTables.RFamily.R12
import Zimin.F42.LabelTables.RFamily.R13
import Zimin.F42.LabelTables.RFamily.R14
import Zimin.F42.LabelTables.RFamily.R15
import Zimin.F42.LabelTables.RFamily.R16
import Zimin.F42.LabelTables.RFamily.R17
import Zimin.F42.LabelTables.RFamily.R18

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables
open Words Z3Full

theorem wit_all : ∀ x ∈ tripList, ∃ r, tWit rdict wordAt3 x r = true :=
  forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 17458307) (l := Tri00.sub) (r := (TTree.node 50388113 Tri01.sub (TTree.node 82383564 Tri02.sub (TTree.node 117127816 Tri03.sub (TTree.node 172057419 Tri04.sub (TTree.node 231415885 Tri05.sub (TTree.node 306978821 Tri06.sub (TTree.node 361665099 Tri07.sub (TTree.node 434178691 Tri08.sub (TTree.node 494994500 Tri09.sub (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub))))))))))))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri00.sub.cont Wit.R00.rows Wit.R00.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 50388113) (l := Tri01.sub) (r := (TTree.node 82383564 Tri02.sub (TTree.node 117127816 Tri03.sub (TTree.node 172057419 Tri04.sub (TTree.node 231415885 Tri05.sub (TTree.node 306978821 Tri06.sub (TTree.node 361665099 Tri07.sub (TTree.node 434178691 Tri08.sub (TTree.node 494994500 Tri09.sub (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub)))))))))))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri01.sub.cont Wit.R01.rows Wit.R01.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 82383564) (l := Tri02.sub) (r := (TTree.node 117127816 Tri03.sub (TTree.node 172057419 Tri04.sub (TTree.node 231415885 Tri05.sub (TTree.node 306978821 Tri06.sub (TTree.node 361665099 Tri07.sub (TTree.node 434178691 Tri08.sub (TTree.node 494994500 Tri09.sub (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub))))))))))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri02.sub.cont Wit.R02.rows Wit.R02.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 117127816) (l := Tri03.sub) (r := (TTree.node 172057419 Tri04.sub (TTree.node 231415885 Tri05.sub (TTree.node 306978821 Tri06.sub (TTree.node 361665099 Tri07.sub (TTree.node 434178691 Tri08.sub (TTree.node 494994500 Tri09.sub (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub)))))))))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri03.sub.cont Wit.R03.rows Wit.R03.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 172057419) (l := Tri04.sub) (r := (TTree.node 231415885 Tri05.sub (TTree.node 306978821 Tri06.sub (TTree.node 361665099 Tri07.sub (TTree.node 434178691 Tri08.sub (TTree.node 494994500 Tri09.sub (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub))))))))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri04.sub.cont Wit.R04.rows Wit.R04.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 231415885) (l := Tri05.sub) (r := (TTree.node 306978821 Tri06.sub (TTree.node 361665099 Tri07.sub (TTree.node 434178691 Tri08.sub (TTree.node 494994500 Tri09.sub (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub)))))))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri05.sub.cont Wit.R05.rows Wit.R05.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 306978821) (l := Tri06.sub) (r := (TTree.node 361665099 Tri07.sub (TTree.node 434178691 Tri08.sub (TTree.node 494994500 Tri09.sub (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub))))))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri06.sub.cont Wit.R06.rows Wit.R06.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 361665099) (l := Tri07.sub) (r := (TTree.node 434178691 Tri08.sub (TTree.node 494994500 Tri09.sub (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub)))))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri07.sub.cont Wit.R07.rows Wit.R07.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 434178691) (l := Tri08.sub) (r := (TTree.node 494994500 Tri09.sub (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub))))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri08.sub.cont Wit.R08.rows Wit.R08.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 494994500) (l := Tri09.sub) (r := (TTree.node 571006094 Tri10.sub (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub)))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri09.sub.cont Wit.R09.rows Wit.R09.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 571006094) (l := Tri10.sub) (r := (TTree.node 625829775 Tri11.sub (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub))))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri10.sub.cont Wit.R10.rows Wit.R10.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 625829775) (l := Tri11.sub) (r := (TTree.node 689587788 Tri12.sub (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub)))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri11.sub.cont Wit.R11.rows Wit.R11.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 689587788) (l := Tri12.sub) (r := (TTree.node 757413064 Tri13.sub (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub))))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri12.sub.cont Wit.R12.rows Wit.R12.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 757413064) (l := Tri13.sub) (r := (TTree.node 807103045 Tri14.sub (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub)))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri13.sub.cont Wit.R13.rows Wit.R13.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 807103045) (l := Tri14.sub) (r := (TTree.node 839342089 Tri15.sub (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub))))
    (zipAll_sound (f := tWit rdict wordAt3) Tri14.sub.cont Wit.R14.rows Wit.R14.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 839342089) (l := Tri15.sub) (r := (TTree.node 876633997 Tri16.sub (TTree.node 908480777 Tri17.sub Tri18.sub)))
    (zipAll_sound (f := tWit rdict wordAt3) Tri15.sub.cont Wit.R15.rows Wit.R15.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 876633997) (l := Tri16.sub) (r := (TTree.node 908480777 Tri17.sub Tri18.sub))
    (zipAll_sound (f := tWit rdict wordAt3) Tri16.sub.cont Wit.R16.rows Wit.R16.ok)
    (forall_node (P := fun x => ∃ r, tWit rdict wordAt3 x r = true) (k := 908480777) (l := Tri17.sub) (r := Tri18.sub)
    (zipAll_sound (f := tWit rdict wordAt3) Tri17.sub.cont Wit.R17.rows Wit.R17.ok)
    (zipAll_sound (f := tWit rdict wordAt3) Tri18.sub.cont Wit.R18.rows Wit.R18.ok))))))))))))))))))
end Zimin.F42.LabelTables
