import Zimin.F42.BlockCatalogue.ReturnData.B0496
import Zimin.F42.BlockCatalogue.ReturnData.B0528
import Zimin.F42.BlockCatalogue.ReturnData.B0560
import Zimin.F42.BlockCatalogue.ReturnData.B0592
import Zimin.F42.BlockCatalogue.ReturnData.B0624
import Zimin.F42.BlockCatalogue.ReturnData.B0656
import Zimin.F42.BlockCatalogue.ReturnData.B0688
import Zimin.F42.BlockCatalogue.ReturnData.B0720

namespace Zimin.F42.BlockCatalogue.ReturnData

def blockJ0496_0560 : ReturnBlock := ReturnBlock.append 32 blockB0496 blockB0528

theorem checkedJ0496_0560 : ReturnBlock.Checked 496 64 192 192 blockJ0496_0560 :=
  ReturnBlock.checked_append checkedB0496 checkedB0528

def blockJ0560_0624 : ReturnBlock := ReturnBlock.append 32 blockB0560 blockB0592

theorem checkedJ0560_0624 : ReturnBlock.Checked 560 64 192 192 blockJ0560_0624 :=
  ReturnBlock.checked_append checkedB0560 checkedB0592

def blockJ0624_0688 : ReturnBlock := ReturnBlock.append 32 blockB0624 blockB0656

theorem checkedJ0624_0688 : ReturnBlock.Checked 624 64 193 191 blockJ0624_0688 :=
  ReturnBlock.checked_append checkedB0624 checkedB0656

def blockJ0688_0752 : ReturnBlock := ReturnBlock.append 32 blockB0688 blockB0720

theorem checkedJ0688_0752 : ReturnBlock.Checked 688 64 192 192 blockJ0688_0752 :=
  ReturnBlock.checked_append checkedB0688 checkedB0720

def blockJ0496_0624 : ReturnBlock := ReturnBlock.append 64 blockJ0496_0560 blockJ0560_0624

theorem checkedJ0496_0624 : ReturnBlock.Checked 496 128 384 384 blockJ0496_0624 :=
  ReturnBlock.checked_append checkedJ0496_0560 checkedJ0560_0624

def blockJ0624_0752 : ReturnBlock := ReturnBlock.append 64 blockJ0624_0688 blockJ0688_0752

theorem checkedJ0624_0752 : ReturnBlock.Checked 624 128 385 383 blockJ0624_0752 :=
  ReturnBlock.checked_append checkedJ0624_0688 checkedJ0688_0752

def blockJ0496_0752 : ReturnBlock := ReturnBlock.append 128 blockJ0496_0624 blockJ0624_0752

theorem checkedJ0496_0752 : ReturnBlock.Checked 496 256 769 767 blockJ0496_0752 :=
  ReturnBlock.checked_append checkedJ0496_0624 checkedJ0624_0752

def blockG02 : ReturnBlock := blockJ0496_0752

theorem checkedG02 : ReturnBlock.Checked 496 256 769 767 blockG02 := checkedJ0496_0752

end Zimin.F42.BlockCatalogue.ReturnData
