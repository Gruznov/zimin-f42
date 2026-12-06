import Zimin.F42.BlockCatalogue.ReturnData.B3312
import Zimin.F42.BlockCatalogue.ReturnData.B3344
import Zimin.F42.BlockCatalogue.ReturnData.B3376
import Zimin.F42.BlockCatalogue.ReturnData.B3408
import Zimin.F42.BlockCatalogue.ReturnData.B3440
import Zimin.F42.BlockCatalogue.ReturnData.B3472

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ3312_3376 : ReturnBlock := ReturnBlock.append 32 blockB3312 blockB3344

theorem checkedJ3312_3376 : ReturnBlock.Checked 3312 64 256 256 blockJ3312_3376 :=
  ReturnBlock.checked_append checkedB3312 checkedB3344

def blockJ3376_3440 : ReturnBlock := ReturnBlock.append 32 blockB3376 blockB3408

theorem checkedJ3376_3440 : ReturnBlock.Checked 3376 64 256 256 blockJ3376_3440 :=
  ReturnBlock.checked_append checkedB3376 checkedB3408

def blockJ3440_3502 : ReturnBlock := ReturnBlock.append 32 blockB3440 blockB3472

theorem checkedJ3440_3502 : ReturnBlock.Checked 3440 62 251 245 blockJ3440_3502 :=
  ReturnBlock.checked_append checkedB3440 checkedB3472

def blockJ3312_3440 : ReturnBlock := ReturnBlock.append 64 blockJ3312_3376 blockJ3376_3440

theorem checkedJ3312_3440 : ReturnBlock.Checked 3312 128 512 512 blockJ3312_3440 :=
  ReturnBlock.checked_append checkedJ3312_3376 checkedJ3376_3440

def blockJ3312_3502 : ReturnBlock := ReturnBlock.append 128 blockJ3312_3440 blockJ3440_3502

theorem checkedJ3312_3502 : ReturnBlock.Checked 3312 190 763 757 blockJ3312_3502 :=
  ReturnBlock.checked_append checkedJ3312_3440 checkedJ3440_3502

def blockG13 : ReturnBlock := blockJ3312_3502

theorem checkedG13 : ReturnBlock.Checked 3312 190 763 757 blockG13 := checkedJ3312_3502

end Zimin.F42.BlockCatalogue.ReturnData
