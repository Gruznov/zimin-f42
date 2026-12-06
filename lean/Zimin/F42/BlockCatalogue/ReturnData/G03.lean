import Zimin.F42.BlockCatalogue.ReturnData.B0752
import Zimin.F42.BlockCatalogue.ReturnData.B0784
import Zimin.F42.BlockCatalogue.ReturnData.B0816
import Zimin.F42.BlockCatalogue.ReturnData.B0848
import Zimin.F42.BlockCatalogue.ReturnData.B0880
import Zimin.F42.BlockCatalogue.ReturnData.B0912
import Zimin.F42.BlockCatalogue.ReturnData.B0944
import Zimin.F42.BlockCatalogue.ReturnData.B0976

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ0752_0816 : ReturnBlock := ReturnBlock.append 32 blockB0752 blockB0784

theorem checkedJ0752_0816 : ReturnBlock.Checked 752 64 192 192 blockJ0752_0816 :=
  ReturnBlock.checked_append checkedB0752 checkedB0784

def blockJ0816_0880 : ReturnBlock := ReturnBlock.append 32 blockB0816 blockB0848

theorem checkedJ0816_0880 : ReturnBlock.Checked 816 64 192 192 blockJ0816_0880 :=
  ReturnBlock.checked_append checkedB0816 checkedB0848

def blockJ0880_0944 : ReturnBlock := ReturnBlock.append 32 blockB0880 blockB0912

theorem checkedJ0880_0944 : ReturnBlock.Checked 880 64 193 191 blockJ0880_0944 :=
  ReturnBlock.checked_append checkedB0880 checkedB0912

def blockJ0944_1008 : ReturnBlock := ReturnBlock.append 32 blockB0944 blockB0976

theorem checkedJ0944_1008 : ReturnBlock.Checked 944 64 192 192 blockJ0944_1008 :=
  ReturnBlock.checked_append checkedB0944 checkedB0976

def blockJ0752_0880 : ReturnBlock := ReturnBlock.append 64 blockJ0752_0816 blockJ0816_0880

theorem checkedJ0752_0880 : ReturnBlock.Checked 752 128 384 384 blockJ0752_0880 :=
  ReturnBlock.checked_append checkedJ0752_0816 checkedJ0816_0880

def blockJ0880_1008 : ReturnBlock := ReturnBlock.append 64 blockJ0880_0944 blockJ0944_1008

theorem checkedJ0880_1008 : ReturnBlock.Checked 880 128 385 383 blockJ0880_1008 :=
  ReturnBlock.checked_append checkedJ0880_0944 checkedJ0944_1008

def blockJ0752_1008 : ReturnBlock := ReturnBlock.append 128 blockJ0752_0880 blockJ0880_1008

theorem checkedJ0752_1008 : ReturnBlock.Checked 752 256 769 767 blockJ0752_1008 :=
  ReturnBlock.checked_append checkedJ0752_0880 checkedJ0880_1008

def blockG03 : ReturnBlock := blockJ0752_1008

theorem checkedG03 : ReturnBlock.Checked 752 256 769 767 blockG03 := checkedJ0752_1008

end Zimin.F42.BlockCatalogue.ReturnData
