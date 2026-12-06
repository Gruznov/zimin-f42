import Zimin.GraphCheck.FullAssembly
import Zimin.GraphCheck.A000
import Zimin.GraphCheck.A001
import Zimin.GraphCheck.A002
import Zimin.GraphCheck.A003
import Zimin.GraphCheck.A004
import Zimin.GraphCheck.A005
import Zimin.GraphCheck.A006
import Zimin.GraphCheck.A007
import Zimin.GraphCheck.A008
import Zimin.GraphCheck.A009
import Zimin.GraphCheck.A010
import Zimin.GraphCheck.A011
import Zimin.GraphCheck.A012
import Zimin.GraphCheck.A013
import Zimin.GraphCheck.A014
import Zimin.GraphCheck.A015
import Zimin.GraphCheck.A016
import Zimin.GraphCheck.A017
import Zimin.GraphCheck.A018
import Zimin.GraphCheck.A019
import Zimin.GraphCheck.A020
import Zimin.GraphCheck.A021
import Zimin.GraphCheck.A022
import Zimin.GraphCheck.A023
import Zimin.GraphCheck.A024
import Zimin.GraphCheck.A025
import Zimin.GraphCheck.A026
import Zimin.GraphCheck.A027
import Zimin.GraphCheck.A028
import Zimin.GraphCheck.A029
import Zimin.GraphCheck.A030
import Zimin.GraphCheck.A031
import Zimin.GraphCheck.A032
import Zimin.GraphCheck.A033
import Zimin.GraphCheck.A034

namespace Zimin.GraphCheck.Complete
open Zimin.Checker Zimin.Bridge Zimin.Chunking Zimin.Data Zimin.Data.Full
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem summary : Summary Zimin.Data.Full.arcs 572 14969022448 :=
  FullAssembly.assemble A000.summary A001.summary A002.summary A003.summary A004.summary A005.summary A006.summary A007.summary A008.summary A009.summary A010.summary A011.summary A012.summary A013.summary A014.summary A015.summary A016.summary A017.summary A018.summary A019.summary A020.summary A021.summary A022.summary A023.summary A024.summary A025.summary A026.summary A027.summary A028.summary A029.summary A030.summary A031.summary A032.summary A033.summary A034.summary
theorem phi0 : Zimin.Bridge.phi d0 Zimin.Data.Full.arcs 7004 7005 = 18616 := FullAssembly.phi0 summary
theorem phi1 : Zimin.Bridge.phi d1 Zimin.Data.Full.arcs 7004 7005 = 1861600000083 := FullAssembly.phi1 summary
theorem upper {es : List (Fin Zimin.Data.Full.arcs.length)}
    (valid : (graph (shape_of_check summary.accepted)).Valid
      Zimin.NumericalPremises.start Zimin.NumericalPremises.finish es) :
    (es.map (fun i => (Zimin.Data.Full.arcs.get i).weight)).sum ≤ 18614 :=
  FullAssembly.upper summary valid
end Zimin.GraphCheck.Complete
