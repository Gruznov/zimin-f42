import Zimin.F42.BlockCatalogue.ReturnData.B1776
import Zimin.F42.BlockCatalogue.ReturnData.B1808
import Zimin.F42.BlockCatalogue.ReturnData.B1840
import Zimin.F42.BlockCatalogue.ReturnData.B1872
import Zimin.F42.BlockCatalogue.ReturnData.B1904
import Zimin.F42.BlockCatalogue.ReturnData.B1936
import Zimin.F42.BlockCatalogue.ReturnData.B1968
import Zimin.F42.BlockCatalogue.ReturnData.B2000

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ1776_1840 : ReturnBlock := ReturnBlock.append 32 blockB1776 blockB1808

theorem checkedJ1776_1840 : ReturnBlock.Checked 1776 64 193 191 blockJ1776_1840 :=
  ReturnBlock.checked_append checkedB1776 checkedB1808

def blockJ1840_1904 : ReturnBlock := ReturnBlock.append 32 blockB1840 blockB1872

theorem checkedJ1840_1904 : ReturnBlock.Checked 1840 64 192 192 blockJ1840_1904 :=
  ReturnBlock.checked_append checkedB1840 checkedB1872

def blockJ1904_1968 : ReturnBlock := ReturnBlock.append 32 blockB1904 blockB1936

theorem checkedJ1904_1968 : ReturnBlock.Checked 1904 64 192 192 blockJ1904_1968 :=
  ReturnBlock.checked_append checkedB1904 checkedB1936

def blockJ1968_2032 : ReturnBlock := ReturnBlock.append 32 blockB1968 blockB2000

theorem checkedJ1968_2032 : ReturnBlock.Checked 1968 64 192 192 blockJ1968_2032 :=
  ReturnBlock.checked_append checkedB1968 checkedB2000

def blockJ1776_1904 : ReturnBlock := ReturnBlock.append 64 blockJ1776_1840 blockJ1840_1904

theorem checkedJ1776_1904 : ReturnBlock.Checked 1776 128 385 383 blockJ1776_1904 :=
  ReturnBlock.checked_append checkedJ1776_1840 checkedJ1840_1904

def blockJ1904_2032 : ReturnBlock := ReturnBlock.append 64 blockJ1904_1968 blockJ1968_2032

theorem checkedJ1904_2032 : ReturnBlock.Checked 1904 128 384 384 blockJ1904_2032 :=
  ReturnBlock.checked_append checkedJ1904_1968 checkedJ1968_2032

def blockJ1776_2032 : ReturnBlock := ReturnBlock.append 128 blockJ1776_1904 blockJ1904_2032

theorem checkedJ1776_2032 : ReturnBlock.Checked 1776 256 769 767 blockJ1776_2032 :=
  ReturnBlock.checked_append checkedJ1776_1904 checkedJ1904_2032

def blockG07 : ReturnBlock := blockJ1776_2032

theorem checkedG07 : ReturnBlock.Checked 1776 256 769 767 blockG07 := checkedJ1776_2032

end Zimin.F42.BlockCatalogue.ReturnData
