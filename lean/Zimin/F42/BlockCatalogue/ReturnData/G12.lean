import Zimin.F42.BlockCatalogue.ReturnData.B3056
import Zimin.F42.BlockCatalogue.ReturnData.B3088
import Zimin.F42.BlockCatalogue.ReturnData.B3120
import Zimin.F42.BlockCatalogue.ReturnData.B3152
import Zimin.F42.BlockCatalogue.ReturnData.B3184
import Zimin.F42.BlockCatalogue.ReturnData.B3216
import Zimin.F42.BlockCatalogue.ReturnData.B3248
import Zimin.F42.BlockCatalogue.ReturnData.B3280

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ3056_3120 : ReturnBlock := ReturnBlock.append 32 blockB3056 blockB3088

theorem checkedJ3056_3120 : ReturnBlock.Checked 3056 64 233 233 blockJ3056_3120 :=
  ReturnBlock.checked_append checkedB3056 checkedB3088

def blockJ3120_3184 : ReturnBlock := ReturnBlock.append 32 blockB3120 blockB3152

theorem checkedJ3120_3184 : ReturnBlock.Checked 3120 64 256 256 blockJ3120_3184 :=
  ReturnBlock.checked_append checkedB3120 checkedB3152

def blockJ3184_3248 : ReturnBlock := ReturnBlock.append 32 blockB3184 blockB3216

theorem checkedJ3184_3248 : ReturnBlock.Checked 3184 64 256 256 blockJ3184_3248 :=
  ReturnBlock.checked_append checkedB3184 checkedB3216

def blockJ3248_3312 : ReturnBlock := ReturnBlock.append 32 blockB3248 blockB3280

theorem checkedJ3248_3312 : ReturnBlock.Checked 3248 64 256 256 blockJ3248_3312 :=
  ReturnBlock.checked_append checkedB3248 checkedB3280

def blockJ3056_3184 : ReturnBlock := ReturnBlock.append 64 blockJ3056_3120 blockJ3120_3184

theorem checkedJ3056_3184 : ReturnBlock.Checked 3056 128 489 489 blockJ3056_3184 :=
  ReturnBlock.checked_append checkedJ3056_3120 checkedJ3120_3184

def blockJ3184_3312 : ReturnBlock := ReturnBlock.append 64 blockJ3184_3248 blockJ3248_3312

theorem checkedJ3184_3312 : ReturnBlock.Checked 3184 128 512 512 blockJ3184_3312 :=
  ReturnBlock.checked_append checkedJ3184_3248 checkedJ3248_3312

def blockJ3056_3312 : ReturnBlock := ReturnBlock.append 128 blockJ3056_3184 blockJ3184_3312

theorem checkedJ3056_3312 : ReturnBlock.Checked 3056 256 1001 1001 blockJ3056_3312 :=
  ReturnBlock.checked_append checkedJ3056_3184 checkedJ3184_3312

def blockG12 : ReturnBlock := blockJ3056_3312

theorem checkedG12 : ReturnBlock.Checked 3056 256 1001 1001 blockG12 := checkedJ3056_3312

end Zimin.F42.BlockCatalogue.ReturnData
