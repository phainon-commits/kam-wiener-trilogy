import KAM.III.PairQuietParts

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow Filter

variable {p V x y z a e : ℝ}

namespace QuietThreshold
variable (d : QuietThreshold p)
include d

theorem direct (hV : Under p V 0.5) (hz : Under p z (-2.0049)) :
    Under p (quietDirectBound V z) (-1.5048) :=
  ((d.inverse.mul hV).mul (d.base.four.mul hz)).relax (by norm_num [slack])

theorem relay (hy : Under p y (-1.5049)) : Under p (quietRelayBound p y) (-1.3368) :=
  ((d.price.mul (Under.power d.base.one 0.168)).mul (d.base.four.mul hy)).relax (by norm_num [slack])

theorem error (hV : Under p V 0.5) (he : Under p e a) (hy : Under p y (-1.5049)) :
    Under p (quietErrorBound V (firstRate p) e y) (a - 0.956) := by
  have h₁₆ := d.base.fee (by norm_num : (0:ℝ) ≤ 16) (by norm_num)
  exact ((d.inverse.mul hV).mul ((h₁₆.mul (d.base.curvature.mul he)).mul hy)).relax
    (by unfold slack; linarith)

theorem early (hV : Under p V 0.5) (hx : Under p x (-0.5049))
    (hy : Under p y (-1.5049)) (hz : Under p z (-2.0049)) :
    Under p (quietEarlyBound V p (firstRate p) x y z) (-1.336) :=
  (((d.relay hy).plus (d.direct hV hz) d.base.two).plus (d.error hV hx hy) d.base.two).relax
    (by norm_num [slack])

theorem remainder (hV : Under p V 0.5) (hy : Under p y (-1.5049)) : Under p
    (firstRate p*(p^(-1.336:ℝ))^2+2*quietErrorBound V (firstRate p) (p^(-1.336:ℝ)) y) (-2.29) :=
  ((d.base.curvature.mul ((Under.power d.base.one (-1.336)).pow 2)).plus
    (d.base.two.mul (d.error hV (Under.power d.base.one (-1.336)) hy)) d.base.two).relax (by norm_num [slack])

theorem transmitted (hy : Under p y (-1.5049)) :
    Under p (2*quietRelayBound p y) (-1.336) :=
  (d.base.two.mul (d.relay hy)).relax (by norm_num [slack])

end QuietThreshold
end KAM.III.History

