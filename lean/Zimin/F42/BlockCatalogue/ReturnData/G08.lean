import Zimin.F42.BlockCatalogue.ReturnData.B2032
import Zimin.F42.BlockCatalogue.ReturnData.B2064
import Zimin.F42.BlockCatalogue.ReturnData.B2096
import Zimin.F42.BlockCatalogue.ReturnData.B2128
import Zimin.F42.BlockCatalogue.ReturnData.B2160
import Zimin.F42.BlockCatalogue.ReturnData.B2192
import Zimin.F42.BlockCatalogue.ReturnData.B2224
import Zimin.F42.BlockCatalogue.ReturnData.B2256

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ2032_2096 : ReturnBlock := ReturnBlock.append 32 blockB2032 blockB2064

theorem checkedJ2032_2096 : ReturnBlock.Checked 2032 64 193 191 blockJ2032_2096 :=
  ReturnBlock.checked_append checkedB2032 checkedB2064

def blockJ2096_2160 : ReturnBlock := ReturnBlock.append 32 blockB2096 blockB2128

theorem checkedJ2096_2160 : ReturnBlock.Checked 2096 64 192 192 blockJ2096_2160 :=
  ReturnBlock.checked_append checkedB2096 checkedB2128

def blockJ2160_2224 : ReturnBlock := ReturnBlock.append 32 blockB2160 blockB2192

theorem checkedJ2160_2224 : ReturnBlock.Checked 2160 64 192 192 blockJ2160_2224 :=
  ReturnBlock.checked_append checkedB2160 checkedB2192

def blockJ2224_2288 : ReturnBlock := ReturnBlock.append 32 blockB2224 blockB2256

theorem checkedJ2224_2288 : ReturnBlock.Checked 2224 64 192 192 blockJ2224_2288 :=
  ReturnBlock.checked_append checkedB2224 checkedB2256

def blockJ2032_2160 : ReturnBlock := ReturnBlock.append 64 blockJ2032_2096 blockJ2096_2160

theorem checkedJ2032_2160 : ReturnBlock.Checked 2032 128 385 383 blockJ2032_2160 :=
  ReturnBlock.checked_append checkedJ2032_2096 checkedJ2096_2160

def blockJ2160_2288 : ReturnBlock := ReturnBlock.append 64 blockJ2160_2224 blockJ2224_2288

theorem checkedJ2160_2288 : ReturnBlock.Checked 2160 128 384 384 blockJ2160_2288 :=
  ReturnBlock.checked_append checkedJ2160_2224 checkedJ2224_2288

def blockJ2032_2288 : ReturnBlock := ReturnBlock.append 128 blockJ2032_2160 blockJ2160_2288

theorem checkedJ2032_2288 : ReturnBlock.Checked 2032 256 769 767 blockJ2032_2288 :=
  ReturnBlock.checked_append checkedJ2032_2160 checkedJ2160_2288

def blockG08 : ReturnBlock := blockJ2032_2288

theorem checkedG08 : ReturnBlock.Checked 2032 256 769 767 blockG08 := checkedJ2032_2288

end Zimin.F42.BlockCatalogue.ReturnData
