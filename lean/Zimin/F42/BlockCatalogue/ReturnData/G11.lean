import Zimin.F42.BlockCatalogue.ReturnData.B2800
import Zimin.F42.BlockCatalogue.ReturnData.B2832
import Zimin.F42.BlockCatalogue.ReturnData.B2864
import Zimin.F42.BlockCatalogue.ReturnData.B2896
import Zimin.F42.BlockCatalogue.ReturnData.B2928
import Zimin.F42.BlockCatalogue.ReturnData.B2960
import Zimin.F42.BlockCatalogue.ReturnData.B2992
import Zimin.F42.BlockCatalogue.ReturnData.B3024

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ2800_2864 : ReturnBlock := ReturnBlock.append 32 blockB2800 blockB2832

theorem checkedJ2800_2864 : ReturnBlock.Checked 2800 64 193 191 blockJ2800_2864 :=
  ReturnBlock.checked_append checkedB2800 checkedB2832

def blockJ2864_2928 : ReturnBlock := ReturnBlock.append 32 blockB2864 blockB2896

theorem checkedJ2864_2928 : ReturnBlock.Checked 2864 64 192 192 blockJ2864_2928 :=
  ReturnBlock.checked_append checkedB2864 checkedB2896

def blockJ2928_2992 : ReturnBlock := ReturnBlock.append 32 blockB2928 blockB2960

theorem checkedJ2928_2992 : ReturnBlock.Checked 2928 64 192 192 blockJ2928_2992 :=
  ReturnBlock.checked_append checkedB2928 checkedB2960

def blockJ2992_3056 : ReturnBlock := ReturnBlock.append 32 blockB2992 blockB3024

theorem checkedJ2992_3056 : ReturnBlock.Checked 2992 64 192 192 blockJ2992_3056 :=
  ReturnBlock.checked_append checkedB2992 checkedB3024

def blockJ2800_2928 : ReturnBlock := ReturnBlock.append 64 blockJ2800_2864 blockJ2864_2928

theorem checkedJ2800_2928 : ReturnBlock.Checked 2800 128 385 383 blockJ2800_2928 :=
  ReturnBlock.checked_append checkedJ2800_2864 checkedJ2864_2928

def blockJ2928_3056 : ReturnBlock := ReturnBlock.append 64 blockJ2928_2992 blockJ2992_3056

theorem checkedJ2928_3056 : ReturnBlock.Checked 2928 128 384 384 blockJ2928_3056 :=
  ReturnBlock.checked_append checkedJ2928_2992 checkedJ2992_3056

def blockJ2800_3056 : ReturnBlock := ReturnBlock.append 128 blockJ2800_2928 blockJ2928_3056

theorem checkedJ2800_3056 : ReturnBlock.Checked 2800 256 769 767 blockJ2800_3056 :=
  ReturnBlock.checked_append checkedJ2800_2928 checkedJ2928_3056

def blockG11 : ReturnBlock := blockJ2800_3056

theorem checkedG11 : ReturnBlock.Checked 2800 256 769 767 blockG11 := checkedJ2800_3056

end Zimin.F42.BlockCatalogue.ReturnData
