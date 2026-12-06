import Zimin.F42.BlockCatalogue.ReturnData.G00
import Zimin.F42.BlockCatalogue.ReturnData.G01
import Zimin.F42.BlockCatalogue.ReturnData.G02
import Zimin.F42.BlockCatalogue.ReturnData.G03
import Zimin.F42.BlockCatalogue.ReturnData.G04
import Zimin.F42.BlockCatalogue.ReturnData.G05
import Zimin.F42.BlockCatalogue.ReturnData.G06
import Zimin.F42.BlockCatalogue.ReturnData.G07
import Zimin.F42.BlockCatalogue.ReturnData.G08
import Zimin.F42.BlockCatalogue.ReturnData.G09
import Zimin.F42.BlockCatalogue.ReturnData.G10
import Zimin.F42.BlockCatalogue.ReturnData.G11
import Zimin.F42.BlockCatalogue.ReturnData.G12
import Zimin.F42.BlockCatalogue.ReturnData.G13

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ0000_0496 : ReturnBlock := ReturnBlock.append 240 blockG00 blockG01

theorem checkedJ0000_0496 : ReturnBlock.Checked 0 496 1914 1908 blockJ0000_0496 :=
  ReturnBlock.checked_append checkedG00 checkedG01

def blockJ0496_1008 : ReturnBlock := ReturnBlock.append 256 blockG02 blockG03

theorem checkedJ0496_1008 : ReturnBlock.Checked 496 512 1538 1534 blockJ0496_1008 :=
  ReturnBlock.checked_append checkedG02 checkedG03

def blockJ1008_1520 : ReturnBlock := ReturnBlock.append 256 blockG04 blockG05

theorem checkedJ1008_1520 : ReturnBlock.Checked 1008 512 1537 1535 blockJ1008_1520 :=
  ReturnBlock.checked_append checkedG04 checkedG05

def blockJ1520_2032 : ReturnBlock := ReturnBlock.append 256 blockG06 blockG07

theorem checkedJ1520_2032 : ReturnBlock.Checked 1520 512 1538 1534 blockJ1520_2032 :=
  ReturnBlock.checked_append checkedG06 checkedG07

def blockJ2032_2544 : ReturnBlock := ReturnBlock.append 256 blockG08 blockG09

theorem checkedJ2032_2544 : ReturnBlock.Checked 2032 512 1537 1535 blockJ2032_2544 :=
  ReturnBlock.checked_append checkedG08 checkedG09

def blockJ2544_3056 : ReturnBlock := ReturnBlock.append 256 blockG10 blockG11

theorem checkedJ2544_3056 : ReturnBlock.Checked 2544 512 1538 1534 blockJ2544_3056 :=
  ReturnBlock.checked_append checkedG10 checkedG11

def blockJ3056_3502 : ReturnBlock := ReturnBlock.append 256 blockG12 blockG13

theorem checkedJ3056_3502 : ReturnBlock.Checked 3056 446 1764 1758 blockJ3056_3502 :=
  ReturnBlock.checked_append checkedG12 checkedG13

def blockJ0000_1008 : ReturnBlock := ReturnBlock.append 496 blockJ0000_0496 blockJ0496_1008

theorem checkedJ0000_1008 : ReturnBlock.Checked 0 1008 3452 3442 blockJ0000_1008 :=
  ReturnBlock.checked_append checkedJ0000_0496 checkedJ0496_1008

def blockJ1008_2032 : ReturnBlock := ReturnBlock.append 512 blockJ1008_1520 blockJ1520_2032

theorem checkedJ1008_2032 : ReturnBlock.Checked 1008 1024 3075 3069 blockJ1008_2032 :=
  ReturnBlock.checked_append checkedJ1008_1520 checkedJ1520_2032

def blockJ2032_3056 : ReturnBlock := ReturnBlock.append 512 blockJ2032_2544 blockJ2544_3056

theorem checkedJ2032_3056 : ReturnBlock.Checked 2032 1024 3075 3069 blockJ2032_3056 :=
  ReturnBlock.checked_append checkedJ2032_2544 checkedJ2544_3056

def blockJ0000_2032 : ReturnBlock := ReturnBlock.append 1008 blockJ0000_1008 blockJ1008_2032

theorem checkedJ0000_2032 : ReturnBlock.Checked 0 2032 6527 6511 blockJ0000_2032 :=
  ReturnBlock.checked_append checkedJ0000_1008 checkedJ1008_2032

def blockJ2032_3502 : ReturnBlock := ReturnBlock.append 1024 blockJ2032_3056 blockJ3056_3502

theorem checkedJ2032_3502 : ReturnBlock.Checked 2032 1470 4839 4827 blockJ2032_3502 :=
  ReturnBlock.checked_append checkedJ2032_3056 checkedJ3056_3502

def blockJ0000_3502 : ReturnBlock := ReturnBlock.append 2032 blockJ0000_2032 blockJ2032_3502

theorem checkedJ0000_3502 : ReturnBlock.Checked 0 3502 11366 11338 blockJ0000_3502 :=
  ReturnBlock.checked_append checkedJ0000_2032 checkedJ2032_3502

def all : ReturnBlock := blockJ0000_3502

theorem all_checked : ReturnBlock.Checked 0 3502 11366 11338 all := checkedJ0000_3502

end Zimin.F42.BlockCatalogue.ReturnData
