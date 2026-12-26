import KAM.III.PairLoudSlopeScale
import KAM.III.PairLoudExactPhase

noncomputable section
namespace KAM.III.History.LoudPhase
open KAM.I Loud Filter

/-- The actual history parameters for all four lifts. -/
structure BlockLift {ω : ℝ} (hw : Irrational ω) (j : ℕ) (A : ℝ)
    (hq : (blocks j).loud=true) where
  parameters : LiftParameters
  K₂ : ℕ
  L : ℕ
  heightIndex : ℤ
  center : parameters.cells=(blocks j).loudCenters hq A
  knum : parameters.tune.K₂=K₂
  lnum : parameters.tune.L=L
  kdiv : parameters.cells.M ∣ (K₂:ℤ)
  ldiv : parameters.cells.P ∣ (L:ℤ)
  lowu : (blocks j).k < L
  highu : (L:ℝ) < 3*(blocks j).k
  beforeQ : L < (blocks j).Q.curr
  κeq : parameters.tune.κ=kappa parameters.cells parameters.shiftU parameters.shiftD
  κsmall : |parameters.tune.κ| ≤ 1/2
  κscale : |parameters.tune.κ| ≤ (16*(2:ℝ)^(e+dExponent)/A)*
    ((blocks j).U.curr:ℝ)^(dExponent-1-mu-χ)
  ratioSmall : parameters.cells.ratio ≤ 1/2
  shot : |parameters.tune.Lstar-parameters.tune.L| ≤ (parameters.cells.P:ℝ)/2
  θU : parameters.shiftU=signedReturn hw (uIndex j)
  θB : parameters.shiftB=signedReturn hw ((words j).length+(blocks j).wait)
  θD : parameters.shiftD=signedReturn hw ((words j).length+(blocks j).wait+1)
  height : parameters.height = parameters.tune.L*parameters.tune.b/2*
    (parameters.cells.c^2-parameters.cells.c/parameters.cells.B)-
      parameters.tune.K₂*(parameters.cells.D:ℝ)^2/(parameters.cells.M:ℝ)^2+
        (heightIndex:ℝ)*(parameters.cells.D:ℝ)^2
  heightBound : |parameters.height| ≤ (parameters.cells.D:ℝ)^2
  switch : parameters.switch=1/100
  slopeLower : loudSlopeLower*((blocks j).U.curr:ℝ)^(-a) ≤ parameters.tune.b
  slopeUpper : parameters.tune.b ≤ loudSlopeUpper*((blocks j).U.curr:ℝ)^(-a)
  etaLower : loudSlopeLower/(3*A)*((blocks j).U.curr:ℝ)^(-0.018:ℝ) ≤ parameters.eta
  etaUpper : parameters.eta ≤ 2*loudSlopeUpper/A*((blocks j).U.curr:ℝ)^(-0.018:ℝ)

theorem block_lift_eventually {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
    (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ j in atTop, ∀ hq : (blocks j).loud=true, Nonempty (BlockLift hw j A hq) := by
  filter_upwards [h.loud_rounding A hA,center_small_eventually A hA,h.loud_kappa_bounds A hA]
    with j hR hS hκ hq
  let b := blocks j
  let d := b.loudCenters hq A
  obtain ⟨K,L,T,hK,hL,hTU,hTm,hTL,hRatio,hκT,hTK,hb,hlo,hhi,hQ,herr⟩ := hR hq
  obtain ⟨hP,hRat,_,_⟩ := hS hq
  have hPK : (d.P:ℝ) ≤ b.k := by
    rw [b.loudCenters_P hq A]
    change (b.P.curr:ℝ) ≤ (b.k:ℝ)/10 at hP
    change (b.P.curr:ℝ) ≤ b.k
    have h₀ : 0 ≤ (b.k:ℝ) := by positivity
    linarith only [hP,h₀]
  have hE := hκ hq
  have hκB : |T.κ| ≤ 1/2 := hκT ▸ hE.2
  have hRatT : T.ratio ≤ 1/2 := hRatio ▸ hRat
  have hLHalf : |T.Lstar-T.L| ≤ T.L/2 := by
    have hLt : (b.k:ℝ) < T.L := hTL.symm ▸ hlo
    exact herr.trans (div_le_div_of_nonneg_right (hPK.trans hLt.le) (by norm_num))
  have hbU : T.U=(b.U.curr:ℝ) := hTU
  have hbm : T.m=((coeff b.slow).curr:ℝ) := hTm
  have hL' : (L:ℝ) ≤ 3*b.k := hhi.le
  obtain ⟨hl₁,hh₁,hl₂,hh₂⟩ := b.loud_slope_scale hq A hA T hb hbU hbm hRatio
    hRatT hκB hLHalf (by rw [hTL]; exact hlo.le) (by rw [hTL]; exact hhi.le)
  have hD : 0 < (d.D:ℝ) := by exact_mod_cast d.Dpos
  let h0 := T.L*T.b/2*(d.c^2-d.c/d.B)-T.K₂*(d.D:ℝ)^2/(d.M:ℝ)^2
  obtain ⟨height,hHeight,J,hJ⟩ := height_choice (d.D:ℝ) h0 hD
  let p : LiftParameters := ⟨d,T,signedReturn hw (uIndex j),
    signedReturn hw ((words j).length+b.wait),signedReturn hw ((words j).length+b.wait+1),
    height,1/100,hTU,hTm,hRatio⟩
  exact ⟨⟨p,K,L,J,rfl,hTK,hTL,hK,hL,by exact_mod_cast hlo,hhi,hQ,hκT,hκB,
    hκT ▸ hE.1,hRat,herr,rfl,rfl,rfl,hJ,hHeight,rfl,hl₁,hh₁,hl₂,hh₂⟩⟩

end KAM.III.History.LoudPhase
