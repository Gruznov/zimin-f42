import Zimin.GraphCheck.Composition
import Zimin.GraphCheck.Prices
import Zimin.Data.Full.Records

/-! Every one of the 35 numeric block summaries is an explicit hypothesis of `assemble`. `Complete` supplies them. -/
namespace Zimin.GraphCheck.FullAssembly
open Zimin.Checker Zimin.Bridge Zimin.Chunking Zimin.Data Zimin.Data.Full
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem assemble
    (h000 : Summary B000.arcs 106 3199737272)
    (h001 : Summary B001.arcs 34 159646260)
    (h002 : Summary B002.arcs 14 598910166)
    (h003 : Summary B003.arcs 38 1104916747)
    (h004 : Summary B004.arcs 14 640736043)
    (h005 : Summary B005.arcs 17 820151504)
    (h006 : Summary B006.arcs 22 796665741)
    (h007 : Summary B007.arcs 15 914469359)
    (h008 : Summary B008.arcs 22 797784442)
    (h009 : Summary B009.arcs 56 884472155)
    (h010 : Summary B010.arcs 22 852964379)
    (h011 : Summary B011.arcs 5 376180796)
    (h012 : Summary B012.arcs 83 353259552)
    (h013 : Summary B013.arcs 118 3006061246)
    (h014 : Summary B014.arcs 0 0)
    (h015 : Summary B015.arcs 0 0)
    (h016 : Summary B016.arcs 0 0)
    (h017 : Summary B017.arcs 0 0)
    (h018 : Summary B018.arcs 0 0)
    (h019 : Summary B019.arcs 0 92957038)
    (h020 : Summary B020.arcs 0 35171858)
    (h021 : Summary B021.arcs 0 22802080)
    (h022 : Summary B022.arcs 0 75320498)
    (h023 : Summary B023.arcs 0 85872978)
    (h024 : Summary B024.arcs 6 22803197)
    (h025 : Summary B025.arcs 0 35176896)
    (h026 : Summary B026.arcs 0 92962241)
    (h027 : Summary B027.arcs 0 0)
    (h028 : Summary B028.arcs 0 0)
    (h029 : Summary B029.arcs 0 0)
    (h030 : Summary B030.arcs 0 0)
    (h031 : Summary B031.arcs 0 0)
    (h032 : Summary B032.arcs 0 0)
    (h033 : Summary B033.arcs 0 0)
    (h034 : Summary B034.arcs 0 0) :
    Summary Zimin.Data.Full.arcs 572 14969022448 := by
  exact (Summary.append ((((B000.arcs ++ B001.arcs) ++ (B002.arcs ++ B003.arcs)) ++ ((B004.arcs ++ B005.arcs) ++ (B006.arcs ++ B007.arcs))) ++ (((B008.arcs ++ B009.arcs) ++ (B010.arcs ++ B011.arcs)) ++ ((B012.arcs ++ B013.arcs) ++ (B014.arcs ++ (B015.arcs ++ B016.arcs))))) ((((B017.arcs ++ B018.arcs) ++ (B019.arcs ++ B020.arcs)) ++ ((B021.arcs ++ B022.arcs) ++ (B023.arcs ++ (B024.arcs ++ B025.arcs)))) ++ (((B026.arcs ++ B027.arcs) ++ (B028.arcs ++ B029.arcs)) ++ ((B030.arcs ++ B031.arcs) ++ (B032.arcs ++ (B033.arcs ++ B034.arcs))))) (Summary.append (((B000.arcs ++ B001.arcs) ++ (B002.arcs ++ B003.arcs)) ++ ((B004.arcs ++ B005.arcs) ++ (B006.arcs ++ B007.arcs))) (((B008.arcs ++ B009.arcs) ++ (B010.arcs ++ B011.arcs)) ++ ((B012.arcs ++ B013.arcs) ++ (B014.arcs ++ (B015.arcs ++ B016.arcs)))) (Summary.append ((B000.arcs ++ B001.arcs) ++ (B002.arcs ++ B003.arcs)) ((B004.arcs ++ B005.arcs) ++ (B006.arcs ++ B007.arcs)) (Summary.append (B000.arcs ++ B001.arcs) (B002.arcs ++ B003.arcs) (Summary.append B000.arcs B001.arcs h000 h001) (Summary.append B002.arcs B003.arcs h002 h003)) (Summary.append (B004.arcs ++ B005.arcs) (B006.arcs ++ B007.arcs) (Summary.append B004.arcs B005.arcs h004 h005) (Summary.append B006.arcs B007.arcs h006 h007))) (Summary.append ((B008.arcs ++ B009.arcs) ++ (B010.arcs ++ B011.arcs)) ((B012.arcs ++ B013.arcs) ++ (B014.arcs ++ (B015.arcs ++ B016.arcs))) (Summary.append (B008.arcs ++ B009.arcs) (B010.arcs ++ B011.arcs) (Summary.append B008.arcs B009.arcs h008 h009) (Summary.append B010.arcs B011.arcs h010 h011)) (Summary.append (B012.arcs ++ B013.arcs) (B014.arcs ++ (B015.arcs ++ B016.arcs)) (Summary.append B012.arcs B013.arcs h012 h013) (Summary.append B014.arcs (B015.arcs ++ B016.arcs) h014 (Summary.append B015.arcs B016.arcs h015 h016))))) (Summary.append (((B017.arcs ++ B018.arcs) ++ (B019.arcs ++ B020.arcs)) ++ ((B021.arcs ++ B022.arcs) ++ (B023.arcs ++ (B024.arcs ++ B025.arcs)))) (((B026.arcs ++ B027.arcs) ++ (B028.arcs ++ B029.arcs)) ++ ((B030.arcs ++ B031.arcs) ++ (B032.arcs ++ (B033.arcs ++ B034.arcs)))) (Summary.append ((B017.arcs ++ B018.arcs) ++ (B019.arcs ++ B020.arcs)) ((B021.arcs ++ B022.arcs) ++ (B023.arcs ++ (B024.arcs ++ B025.arcs))) (Summary.append (B017.arcs ++ B018.arcs) (B019.arcs ++ B020.arcs) (Summary.append B017.arcs B018.arcs h017 h018) (Summary.append B019.arcs B020.arcs h019 h020)) (Summary.append (B021.arcs ++ B022.arcs) (B023.arcs ++ (B024.arcs ++ B025.arcs)) (Summary.append B021.arcs B022.arcs h021 h022) (Summary.append B023.arcs (B024.arcs ++ B025.arcs) h023 (Summary.append B024.arcs B025.arcs h024 h025)))) (Summary.append ((B026.arcs ++ B027.arcs) ++ (B028.arcs ++ B029.arcs)) ((B030.arcs ++ B031.arcs) ++ (B032.arcs ++ (B033.arcs ++ B034.arcs))) (Summary.append (B026.arcs ++ B027.arcs) (B028.arcs ++ B029.arcs) (Summary.append B026.arcs B027.arcs h026 h027) (Summary.append B028.arcs B029.arcs h028 h029)) (Summary.append (B030.arcs ++ B031.arcs) (B032.arcs ++ (B033.arcs ++ B034.arcs)) (Summary.append B030.arcs B031.arcs h030 h031) (Summary.append B032.arcs (B033.arcs ++ B034.arcs) h032 (Summary.append B033.arcs B034.arcs h033 h034))))))

theorem phi0 (h : Summary Zimin.Data.Full.arcs 572 14969022448) :
    Zimin.Bridge.phi d0 Zimin.Data.Full.arcs 7004 7005 = 18616 := by
  rw [phi_from_totals d0 Zimin.Data.Full.arcs 7004 7005 18006 572 Prices.price0 h.omission0,
    Zimin.NumericalPremises.boundary_potentials.1,
    Zimin.NumericalPremises.boundary_potentials.2.1]
  decide

theorem phi1 (h : Summary Zimin.Data.Full.arcs 572 14969022448) :
    Zimin.Bridge.phi d1 Zimin.Data.Full.arcs 7004 7005 = 1861600000083 := by
  rw [phi_from_totals d1 Zimin.Data.Full.arcs 7004 7005 1842830977635 14969022448
    Prices.price1 h.omission1, Zimin.NumericalPremises.boundary_potentials.2.2.1,
    Zimin.NumericalPremises.boundary_potentials.2.2.2]
  decide

/-- The numerical summary is a hypothesis here; nothing about words is asserted. -/
theorem upper (h : Summary Zimin.Data.Full.arcs 572 14969022448)
    {es : List (Fin Zimin.Data.Full.arcs.length)}
    (valid : (graph (shape_of_check h.accepted)).Valid
      Zimin.NumericalPremises.start Zimin.NumericalPremises.finish es) :
    (es.map (fun i => (Zimin.Data.Full.arcs.get i).weight)).sum ≤ 18614 :=
  Zimin.NumericalPremises.conditional_upper h.accepted Zimin.Data.Full.first
    Zimin.Data.Full.mandatory (phi0 h) (phi1 h) valid
end Zimin.GraphCheck.FullAssembly
