import Zimin.F42.BlockCatalogue.ReturnData.B0240
import Zimin.F42.BlockCatalogue.ReturnData.B0272
import Zimin.F42.BlockCatalogue.ReturnData.B0304
import Zimin.F42.BlockCatalogue.ReturnData.B0336
import Zimin.F42.BlockCatalogue.ReturnData.B0368
import Zimin.F42.BlockCatalogue.ReturnData.B0400
import Zimin.F42.BlockCatalogue.ReturnData.B0432
import Zimin.F42.BlockCatalogue.ReturnData.B0464

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ0240_0304 : ReturnBlock := ReturnBlock.append 32 blockB0240 blockB0272

theorem checkedJ0240_0304 : ReturnBlock.Checked 240 64 256 256 blockJ0240_0304 :=
  ReturnBlock.checked_append checkedB0240 checkedB0272

def blockJ0304_0368 : ReturnBlock := ReturnBlock.append 32 blockB0304 blockB0336

theorem checkedJ0304_0368 : ReturnBlock.Checked 304 64 256 256 blockJ0304_0368 :=
  ReturnBlock.checked_append checkedB0304 checkedB0336

def blockJ0368_0432 : ReturnBlock := ReturnBlock.append 32 blockB0368 blockB0400

theorem checkedJ0368_0432 : ReturnBlock.Checked 368 64 247 247 blockJ0368_0432 :=
  ReturnBlock.checked_append checkedB0368 checkedB0400

def blockJ0432_0496 : ReturnBlock := ReturnBlock.append 32 blockB0432 blockB0464

theorem checkedJ0432_0496 : ReturnBlock.Checked 432 64 192 192 blockJ0432_0496 :=
  ReturnBlock.checked_append checkedB0432 checkedB0464

def blockJ0240_0368 : ReturnBlock := ReturnBlock.append 64 blockJ0240_0304 blockJ0304_0368

theorem checkedJ0240_0368 : ReturnBlock.Checked 240 128 512 512 blockJ0240_0368 :=
  ReturnBlock.checked_append checkedJ0240_0304 checkedJ0304_0368

def blockJ0368_0496 : ReturnBlock := ReturnBlock.append 64 blockJ0368_0432 blockJ0432_0496

theorem checkedJ0368_0496 : ReturnBlock.Checked 368 128 439 439 blockJ0368_0496 :=
  ReturnBlock.checked_append checkedJ0368_0432 checkedJ0432_0496

def blockJ0240_0496 : ReturnBlock := ReturnBlock.append 128 blockJ0240_0368 blockJ0368_0496

theorem checkedJ0240_0496 : ReturnBlock.Checked 240 256 951 951 blockJ0240_0496 :=
  ReturnBlock.checked_append checkedJ0240_0368 checkedJ0368_0496

def blockG01 : ReturnBlock := blockJ0240_0496

theorem checkedG01 : ReturnBlock.Checked 240 256 951 951 blockG01 := checkedJ0240_0496

end Zimin.F42.BlockCatalogue.ReturnData
