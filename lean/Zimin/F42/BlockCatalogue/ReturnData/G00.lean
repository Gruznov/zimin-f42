import Zimin.F42.BlockCatalogue.ReturnData.B0000
import Zimin.F42.BlockCatalogue.ReturnData.B0016
import Zimin.F42.BlockCatalogue.ReturnData.B0048
import Zimin.F42.BlockCatalogue.ReturnData.B0080
import Zimin.F42.BlockCatalogue.ReturnData.B0112
import Zimin.F42.BlockCatalogue.ReturnData.B0144
import Zimin.F42.BlockCatalogue.ReturnData.B0176
import Zimin.F42.BlockCatalogue.ReturnData.B0208

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ0000_0048 : ReturnBlock := ReturnBlock.append 16 blockB0000 blockB0016

theorem checkedJ0000_0048 : ReturnBlock.Checked 0 48 195 189 blockJ0000_0048 :=
  ReturnBlock.checked_append checkedB0000 checkedB0016

def blockJ0048_0112 : ReturnBlock := ReturnBlock.append 32 blockB0048 blockB0080

theorem checkedJ0048_0112 : ReturnBlock.Checked 48 64 256 256 blockJ0048_0112 :=
  ReturnBlock.checked_append checkedB0048 checkedB0080

def blockJ0112_0176 : ReturnBlock := ReturnBlock.append 32 blockB0112 blockB0144

theorem checkedJ0112_0176 : ReturnBlock.Checked 112 64 256 256 blockJ0112_0176 :=
  ReturnBlock.checked_append checkedB0112 checkedB0144

def blockJ0176_0240 : ReturnBlock := ReturnBlock.append 32 blockB0176 blockB0208

theorem checkedJ0176_0240 : ReturnBlock.Checked 176 64 256 256 blockJ0176_0240 :=
  ReturnBlock.checked_append checkedB0176 checkedB0208

def blockJ0000_0112 : ReturnBlock := ReturnBlock.append 48 blockJ0000_0048 blockJ0048_0112

theorem checkedJ0000_0112 : ReturnBlock.Checked 0 112 451 445 blockJ0000_0112 :=
  ReturnBlock.checked_append checkedJ0000_0048 checkedJ0048_0112

def blockJ0112_0240 : ReturnBlock := ReturnBlock.append 64 blockJ0112_0176 blockJ0176_0240

theorem checkedJ0112_0240 : ReturnBlock.Checked 112 128 512 512 blockJ0112_0240 :=
  ReturnBlock.checked_append checkedJ0112_0176 checkedJ0176_0240

def blockJ0000_0240 : ReturnBlock := ReturnBlock.append 112 blockJ0000_0112 blockJ0112_0240

theorem checkedJ0000_0240 : ReturnBlock.Checked 0 240 963 957 blockJ0000_0240 :=
  ReturnBlock.checked_append checkedJ0000_0112 checkedJ0112_0240

def blockG00 : ReturnBlock := blockJ0000_0240

theorem checkedG00 : ReturnBlock.Checked 0 240 963 957 blockG00 := checkedJ0000_0240

end Zimin.F42.BlockCatalogue.ReturnData
