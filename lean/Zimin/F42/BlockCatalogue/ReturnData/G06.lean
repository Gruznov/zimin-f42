import Zimin.F42.BlockCatalogue.ReturnData.B1520
import Zimin.F42.BlockCatalogue.ReturnData.B1552
import Zimin.F42.BlockCatalogue.ReturnData.B1584
import Zimin.F42.BlockCatalogue.ReturnData.B1616
import Zimin.F42.BlockCatalogue.ReturnData.B1648
import Zimin.F42.BlockCatalogue.ReturnData.B1680
import Zimin.F42.BlockCatalogue.ReturnData.B1712
import Zimin.F42.BlockCatalogue.ReturnData.B1744

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ1520_1584 : ReturnBlock := ReturnBlock.append 32 blockB1520 blockB1552

theorem checkedJ1520_1584 : ReturnBlock.Checked 1520 64 192 192 blockJ1520_1584 :=
  ReturnBlock.checked_append checkedB1520 checkedB1552

def blockJ1584_1648 : ReturnBlock := ReturnBlock.append 32 blockB1584 blockB1616

theorem checkedJ1584_1648 : ReturnBlock.Checked 1584 64 192 192 blockJ1584_1648 :=
  ReturnBlock.checked_append checkedB1584 checkedB1616

def blockJ1648_1712 : ReturnBlock := ReturnBlock.append 32 blockB1648 blockB1680

theorem checkedJ1648_1712 : ReturnBlock.Checked 1648 64 193 191 blockJ1648_1712 :=
  ReturnBlock.checked_append checkedB1648 checkedB1680

def blockJ1712_1776 : ReturnBlock := ReturnBlock.append 32 blockB1712 blockB1744

theorem checkedJ1712_1776 : ReturnBlock.Checked 1712 64 192 192 blockJ1712_1776 :=
  ReturnBlock.checked_append checkedB1712 checkedB1744

def blockJ1520_1648 : ReturnBlock := ReturnBlock.append 64 blockJ1520_1584 blockJ1584_1648

theorem checkedJ1520_1648 : ReturnBlock.Checked 1520 128 384 384 blockJ1520_1648 :=
  ReturnBlock.checked_append checkedJ1520_1584 checkedJ1584_1648

def blockJ1648_1776 : ReturnBlock := ReturnBlock.append 64 blockJ1648_1712 blockJ1712_1776

theorem checkedJ1648_1776 : ReturnBlock.Checked 1648 128 385 383 blockJ1648_1776 :=
  ReturnBlock.checked_append checkedJ1648_1712 checkedJ1712_1776

def blockJ1520_1776 : ReturnBlock := ReturnBlock.append 128 blockJ1520_1648 blockJ1648_1776

theorem checkedJ1520_1776 : ReturnBlock.Checked 1520 256 769 767 blockJ1520_1776 :=
  ReturnBlock.checked_append checkedJ1520_1648 checkedJ1648_1776

def blockG06 : ReturnBlock := blockJ1520_1776

theorem checkedG06 : ReturnBlock.Checked 1520 256 769 767 blockG06 := checkedJ1520_1776

end Zimin.F42.BlockCatalogue.ReturnData
