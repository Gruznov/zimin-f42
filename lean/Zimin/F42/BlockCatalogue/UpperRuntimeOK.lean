import Zimin.F42.BlockCatalogue.UpperRuntime
import Zimin.F42.BlockCatalogue.UpperLengths

namespace Zimin.F42.BlockCatalogue.FastCover

theorem runtimeCap_eq : runtimeCap = capAt := rfl

set_option maxRecDepth 100000 in
theorem runtimeLen_eq : runtimeLen = lengthAt := rfl

end Zimin.F42.BlockCatalogue.FastCover
