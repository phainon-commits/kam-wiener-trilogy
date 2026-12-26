import KAM.III.FlowThreshold

/-! Arithmetic of the two passes, including the quadratic error of the lift. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open Filter KAM.II KAM.III.Moment KAM.III.Lattice
variable {ω p t V x y z m n a e : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j L K : ℕ}

namespace Threshold
variable (d : Threshold p)
include d

theorem direct (hV : Under p V 0.5) (hz : Under p z (-2.0049)) :
    Under p (directBound V z) (-1.5048) :=
  ((d.inverse.mul hV).mul (d.four.mul hz)).relax (by norm_num [slack])

theorem relay (hy : Under p y (-1.5049)) : Under p (relayBound p y) (-1.3368) :=
  ((d.price.mul (Under.power d.one 0.168)).mul (d.four.mul hy)).relax (by norm_num [slack])

theorem error (hV : Under p V 0.5) (he : Under p e a) (hy : Under p y (-1.5049)) :
    Under p (errorBound V (firstRate p) e y) (a - 0.956) := by
  have h₁₆ := d.fee (by norm_num : (0:ℝ) ≤ 16) (by norm_num)
  exact ((d.inverse.mul hV).mul ((h₁₆.mul (d.curvature.mul he)).mul hy)).relax
    (by unfold slack; linarith)

theorem early (hV : Under p V 0.5) (hx : Under p x (-0.5049))
    (hy : Under p y (-1.5049)) (hz : Under p z (-2.0049)) :
    Under p (earlyBound V p (firstRate p) x y z) (-1.336) :=
  (((d.relay hy).plus (d.direct hV hz) d.two).plus (d.error hV hx hy) d.two).relax
    (by norm_num [slack])

theorem remainder (hV : Under p V 0.5) (hy : Under p y (-1.5049)) : Under p
    (rate p*(p^(-1.336:ℝ))^2+2*errorBound V (firstRate p) (p^(-1.336:ℝ)) y) (-2.29) :=
  ((d.loose.mul ((Under.power d.one (-1.336)).pow 2)).plus
    (d.two.mul (d.error hV (Under.power d.one (-1.336)) hy)) d.two).relax (by norm_num [slack])

theorem transmitted (ht : 0 ≤ t) (ha : t ≤ 1) :
    Under p (2*relayBound p (allRate p t)) (-1.336) :=
  (d.two.mul (d.relay (d.current ht ha))).relax (by norm_num [slack])

end Threshold
end KAM.III.Flow
