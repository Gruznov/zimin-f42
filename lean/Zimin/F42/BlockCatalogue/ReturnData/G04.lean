import Zimin.F42.BlockCatalogue.ReturnData.B1008
import Zimin.F42.BlockCatalogue.ReturnData.B1040
import Zimin.F42.BlockCatalogue.ReturnData.B1072
import Zimin.F42.BlockCatalogue.ReturnData.B1104
import Zimin.F42.BlockCatalogue.ReturnData.B1136
import Zimin.F42.BlockCatalogue.ReturnData.B1168
import Zimin.F42.BlockCatalogue.ReturnData.B1200
import Zimin.F42.BlockCatalogue.ReturnData.B1232

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ1008_1072 : ReturnBlock := ReturnBlock.append 32 blockB1008 blockB1040

theorem checkedJ1008_1072 : ReturnBlock.Checked 1008 64 192 192 blockJ1008_1072 :=
  ReturnBlock.checked_append checkedB1008 checkedB1040

def blockJ1072_1136 : ReturnBlock := ReturnBlock.append 32 blockB1072 blockB1104

theorem checkedJ1072_1136 : ReturnBlock.Checked 1072 64 192 192 blockJ1072_1136 :=
  ReturnBlock.checked_append checkedB1072 checkedB1104

def blockJ1136_1200 : ReturnBlock := ReturnBlock.append 32 blockB1136 blockB1168

theorem checkedJ1136_1200 : ReturnBlock.Checked 1136 64 192 192 blockJ1136_1200 :=
  ReturnBlock.checked_append checkedB1136 checkedB1168

def blockJ1200_1264 : ReturnBlock := ReturnBlock.append 32 blockB1200 blockB1232

theorem checkedJ1200_1264 : ReturnBlock.Checked 1200 64 192 192 blockJ1200_1264 :=
  ReturnBlock.checked_append checkedB1200 checkedB1232

def blockJ1008_1136 : ReturnBlock := ReturnBlock.append 64 blockJ1008_1072 blockJ1072_1136

theorem checkedJ1008_1136 : ReturnBlock.Checked 1008 128 384 384 blockJ1008_1136 :=
  ReturnBlock.checked_append checkedJ1008_1072 checkedJ1072_1136

def blockJ1136_1264 : ReturnBlock := ReturnBlock.append 64 blockJ1136_1200 blockJ1200_1264

theorem checkedJ1136_1264 : ReturnBlock.Checked 1136 128 384 384 blockJ1136_1264 :=
  ReturnBlock.checked_append checkedJ1136_1200 checkedJ1200_1264

def blockJ1008_1264 : ReturnBlock := ReturnBlock.append 128 blockJ1008_1136 blockJ1136_1264

theorem checkedJ1008_1264 : ReturnBlock.Checked 1008 256 768 768 blockJ1008_1264 :=
  ReturnBlock.checked_append checkedJ1008_1136 checkedJ1136_1264

def blockG04 : ReturnBlock := blockJ1008_1264

theorem checkedG04 : ReturnBlock.Checked 1008 256 768 768 blockG04 := checkedJ1008_1264

end Zimin.F42.BlockCatalogue.ReturnData
