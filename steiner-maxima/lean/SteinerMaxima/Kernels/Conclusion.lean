module

public import SteinerMaxima.Kernels.Construction

@[expose] public section

/-! The local kernel expansion in arities three and four. -/

namespace SteinerMaxima

theorem kernelExpansion : KernelExpansion := Kernels.sufficient Kernels.build3 Kernels.build4

end SteinerMaxima
