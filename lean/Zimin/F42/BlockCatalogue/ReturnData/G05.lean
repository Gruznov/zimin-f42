import Zimin.F42.BlockCatalogue.ReturnData.B1264
import Zimin.F42.BlockCatalogue.ReturnData.B1296
import Zimin.F42.BlockCatalogue.ReturnData.B1328
import Zimin.F42.BlockCatalogue.ReturnData.B1360
import Zimin.F42.BlockCatalogue.ReturnData.B1392
import Zimin.F42.BlockCatalogue.ReturnData.B1424
import Zimin.F42.BlockCatalogue.ReturnData.B1456
import Zimin.F42.BlockCatalogue.ReturnData.B1488

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ1264_1328 : ReturnBlock := ReturnBlock.append 32 blockB1264 blockB1296

theorem checkedJ1264_1328 : ReturnBlock.Checked 1264 64 192 192 blockJ1264_1328 :=
  ReturnBlock.checked_append checkedB1264 checkedB1296

def blockJ1328_1392 : ReturnBlock := ReturnBlock.append 32 blockB1328 blockB1360

theorem checkedJ1328_1392 : ReturnBlock.Checked 1328 64 192 192 blockJ1328_1392 :=
  ReturnBlock.checked_append checkedB1328 checkedB1360

def blockJ1392_1456 : ReturnBlock := ReturnBlock.append 32 blockB1392 blockB1424

theorem checkedJ1392_1456 : ReturnBlock.Checked 1392 64 193 191 blockJ1392_1456 :=
  ReturnBlock.checked_append checkedB1392 checkedB1424

def blockJ1456_1520 : ReturnBlock := ReturnBlock.append 32 blockB1456 blockB1488

theorem checkedJ1456_1520 : ReturnBlock.Checked 1456 64 192 192 blockJ1456_1520 :=
  ReturnBlock.checked_append checkedB1456 checkedB1488

def blockJ1264_1392 : ReturnBlock := ReturnBlock.append 64 blockJ1264_1328 blockJ1328_1392

theorem checkedJ1264_1392 : ReturnBlock.Checked 1264 128 384 384 blockJ1264_1392 :=
  ReturnBlock.checked_append checkedJ1264_1328 checkedJ1328_1392

def blockJ1392_1520 : ReturnBlock := ReturnBlock.append 64 blockJ1392_1456 blockJ1456_1520

theorem checkedJ1392_1520 : ReturnBlock.Checked 1392 128 385 383 blockJ1392_1520 :=
  ReturnBlock.checked_append checkedJ1392_1456 checkedJ1456_1520

def blockJ1264_1520 : ReturnBlock := ReturnBlock.append 128 blockJ1264_1392 blockJ1392_1520

theorem checkedJ1264_1520 : ReturnBlock.Checked 1264 256 769 767 blockJ1264_1520 :=
  ReturnBlock.checked_append checkedJ1264_1392 checkedJ1392_1520

def blockG05 : ReturnBlock := blockJ1264_1520

theorem checkedG05 : ReturnBlock.Checked 1264 256 769 767 blockG05 := checkedJ1264_1520

end Zimin.F42.BlockCatalogue.ReturnData
