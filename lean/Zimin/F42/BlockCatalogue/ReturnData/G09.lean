import Zimin.F42.BlockCatalogue.ReturnData.B2288
import Zimin.F42.BlockCatalogue.ReturnData.B2320
import Zimin.F42.BlockCatalogue.ReturnData.B2352
import Zimin.F42.BlockCatalogue.ReturnData.B2384
import Zimin.F42.BlockCatalogue.ReturnData.B2416
import Zimin.F42.BlockCatalogue.ReturnData.B2448
import Zimin.F42.BlockCatalogue.ReturnData.B2480
import Zimin.F42.BlockCatalogue.ReturnData.B2512

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ2288_2352 : ReturnBlock := ReturnBlock.append 32 blockB2288 blockB2320

theorem checkedJ2288_2352 : ReturnBlock.Checked 2288 64 192 192 blockJ2288_2352 :=
  ReturnBlock.checked_append checkedB2288 checkedB2320

def blockJ2352_2416 : ReturnBlock := ReturnBlock.append 32 blockB2352 blockB2384

theorem checkedJ2352_2416 : ReturnBlock.Checked 2352 64 192 192 blockJ2352_2416 :=
  ReturnBlock.checked_append checkedB2352 checkedB2384

def blockJ2416_2480 : ReturnBlock := ReturnBlock.append 32 blockB2416 blockB2448

theorem checkedJ2416_2480 : ReturnBlock.Checked 2416 64 192 192 blockJ2416_2480 :=
  ReturnBlock.checked_append checkedB2416 checkedB2448

def blockJ2480_2544 : ReturnBlock := ReturnBlock.append 32 blockB2480 blockB2512

theorem checkedJ2480_2544 : ReturnBlock.Checked 2480 64 192 192 blockJ2480_2544 :=
  ReturnBlock.checked_append checkedB2480 checkedB2512

def blockJ2288_2416 : ReturnBlock := ReturnBlock.append 64 blockJ2288_2352 blockJ2352_2416

theorem checkedJ2288_2416 : ReturnBlock.Checked 2288 128 384 384 blockJ2288_2416 :=
  ReturnBlock.checked_append checkedJ2288_2352 checkedJ2352_2416

def blockJ2416_2544 : ReturnBlock := ReturnBlock.append 64 blockJ2416_2480 blockJ2480_2544

theorem checkedJ2416_2544 : ReturnBlock.Checked 2416 128 384 384 blockJ2416_2544 :=
  ReturnBlock.checked_append checkedJ2416_2480 checkedJ2480_2544

def blockJ2288_2544 : ReturnBlock := ReturnBlock.append 128 blockJ2288_2416 blockJ2416_2544

theorem checkedJ2288_2544 : ReturnBlock.Checked 2288 256 768 768 blockJ2288_2544 :=
  ReturnBlock.checked_append checkedJ2288_2416 checkedJ2416_2544

def blockG09 : ReturnBlock := blockJ2288_2544

theorem checkedG09 : ReturnBlock.Checked 2288 256 768 768 blockG09 := checkedJ2288_2544

end Zimin.F42.BlockCatalogue.ReturnData
