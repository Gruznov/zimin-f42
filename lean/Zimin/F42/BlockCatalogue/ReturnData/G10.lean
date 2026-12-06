import Zimin.F42.BlockCatalogue.ReturnData.B2544
import Zimin.F42.BlockCatalogue.ReturnData.B2576
import Zimin.F42.BlockCatalogue.ReturnData.B2608
import Zimin.F42.BlockCatalogue.ReturnData.B2640
import Zimin.F42.BlockCatalogue.ReturnData.B2672
import Zimin.F42.BlockCatalogue.ReturnData.B2704
import Zimin.F42.BlockCatalogue.ReturnData.B2736
import Zimin.F42.BlockCatalogue.ReturnData.B2768

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ2544_2608 : ReturnBlock := ReturnBlock.append 32 blockB2544 blockB2576

theorem checkedJ2544_2608 : ReturnBlock.Checked 2544 64 192 192 blockJ2544_2608 :=
  ReturnBlock.checked_append checkedB2544 checkedB2576

def blockJ2608_2672 : ReturnBlock := ReturnBlock.append 32 blockB2608 blockB2640

theorem checkedJ2608_2672 : ReturnBlock.Checked 2608 64 193 191 blockJ2608_2672 :=
  ReturnBlock.checked_append checkedB2608 checkedB2640

def blockJ2672_2736 : ReturnBlock := ReturnBlock.append 32 blockB2672 blockB2704

theorem checkedJ2672_2736 : ReturnBlock.Checked 2672 64 192 192 blockJ2672_2736 :=
  ReturnBlock.checked_append checkedB2672 checkedB2704

def blockJ2736_2800 : ReturnBlock := ReturnBlock.append 32 blockB2736 blockB2768

theorem checkedJ2736_2800 : ReturnBlock.Checked 2736 64 192 192 blockJ2736_2800 :=
  ReturnBlock.checked_append checkedB2736 checkedB2768

def blockJ2544_2672 : ReturnBlock := ReturnBlock.append 64 blockJ2544_2608 blockJ2608_2672

theorem checkedJ2544_2672 : ReturnBlock.Checked 2544 128 385 383 blockJ2544_2672 :=
  ReturnBlock.checked_append checkedJ2544_2608 checkedJ2608_2672

def blockJ2672_2800 : ReturnBlock := ReturnBlock.append 64 blockJ2672_2736 blockJ2736_2800

theorem checkedJ2672_2800 : ReturnBlock.Checked 2672 128 384 384 blockJ2672_2800 :=
  ReturnBlock.checked_append checkedJ2672_2736 checkedJ2736_2800

def blockJ2544_2800 : ReturnBlock := ReturnBlock.append 128 blockJ2544_2672 blockJ2672_2800

theorem checkedJ2544_2800 : ReturnBlock.Checked 2544 256 769 767 blockJ2544_2800 :=
  ReturnBlock.checked_append checkedJ2544_2672 checkedJ2672_2800

def blockG10 : ReturnBlock := blockJ2544_2800

theorem checkedG10 : ReturnBlock.Checked 2544 256 769 767 blockG10 := checkedJ2544_2800

end Zimin.F42.BlockCatalogue.ReturnData
