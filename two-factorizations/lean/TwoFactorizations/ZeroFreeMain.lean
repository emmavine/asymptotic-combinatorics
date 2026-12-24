module

public import TwoFactorizations.ZeroDiscStepB
public import TwoFactorizations.ZeroDiscSaddle

/-!
# `zeroFree : ZeroFree`
-/

@[expose] public section

namespace TwoFactorizations

theorem zeroFreeDisc : ZeroFreeDisc := zeroFreeDisc_of_three identityStep clusterStep saddleStep

theorem zeroFree : ZeroFree := zeroFree_of_disc zeroFreeDisc

end TwoFactorizations
