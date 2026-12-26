import KAM.I.FormalOffset
import KAM.I.FormalSolveAbstract

namespace KAM.I.Coeff.Laurent

/-- Constants incurred by the normalized marked inverse, excluding its two
inverse multipliers and its input source. -/
def markedBudgetConstant (n : ℕ) (H A C : ℝ) : ℝ :=
  let L : ℝ := 2^(2*n)
  L*H*(1+L*H)*(L*A)*(1+L*C*(L*A))*(L*H)

/-- Bound the concrete marked-inverse expression, including both mean
corrections. The constants do not use a small-divisor estimate. The two
inverse multipliers enter once each at the marked momentum. -/
theorem markedWeightedVector (k : Fin n → ℤ) (m : ℤ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h g aInv : Modes (Jet ℂ n)) (cInv : Jet ℂ n)
    (H A C G D E : ℝ)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hC : 0 ≤ C) (hG : 0 ≤ G) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hs : HasMomentum k h) (ha : HasMomentum k aInv)
    (hc : HasMomentum k (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) cInv))
    (hg : HasOffset k m g)
    (hHb : WeightedRows w H h) (hAb : WeightedRows w A aInv)
    (hCb : WeightedRows w C (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) cInv))
    (hGb : WeightedRows w G g)
    (sM sP : ℤ → ℂ)
    (hDM : ∀ S : Mask n, ‖sM (m+S.momentum k)‖ ≤ D)
    (hEP : ∀ S : Mask n, ‖sP (m+S.momentum k)‖ ≤ E) :
    WeightedRows w (markedBudgetConstant n H A C*G*D*E)
      (normalizedMarkedVector mean
        (multiplier (fun j => embedScalar n (sP j)))
        (multiplier (fun j => embedScalar n (sM j))) aInv cInv h g) := by
  let L : ℝ := 2^(2*n)
  let q := h*g
  have hq : HasOffset k m q := by simpa only [zero_add] using hs.offset_zero.mul hg
  have hqb : WeightedRows w (L*H*G) q := hHb.mul hs hw hH hG hGb
  let z := multiplier (fun j => embedScalar n (sM j)) q
  let Z := D*(L*H*G)
  have hz : HasOffset k m z := hq.embed_multiplier sM
  have hzb : WeightedRows w Z z :=
    hq.multiplier_budget w (L*H*G) D hqb hD sM hDM
  have hZ : 0 ≤ Z := by dsimp [Z,L]; positivity
  let aZ := aInv*z
  have haz : HasOffset k m aZ := by simpa only [zero_add] using ha.offset_zero.mul hz
  have hazb : WeightedRows w (L*A*Z) aZ := hAb.mul ha hw hA hZ hzb
  have hAZ : 0 ≤ L*A*Z := by dsimp [L]; positivity
  let cMode := algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (-(mean aZ*cInv))
  have hcMode : cMode = -(algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) cInv *
      algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (mean aZ)) := by
    dsimp only [cMode]
    rw [map_neg, map_mul (algebraMap (Jet ℂ n) (Modes (Jet ℂ n))), mul_comm]
  let cB := L*C*(L*A*Z)
  have hcs : HasOffset k m cMode := by
    rw [hcMode]
    simpa only [zero_add] using (hc.offset_zero.mul haz.mean_mode).neg
  have hcb : WeightedRows w cB cMode := by
    rw [hcMode]
    exact (hCb.mul hc hw hC hAZ hazb.mean_mode).neg
  have hcB : 0 ≤ cB := by dsimp [cB,L]; positivity
  let x := aInv*(z+cMode)
  let X := L*A*(Z+cB)
  have hx : HasOffset k m x := by
    simpa only [zero_add] using ha.offset_zero.mul (hz.add hcs)
  have hxb : WeightedRows w X x := hAb.mul ha hw hA (add_nonneg hZ hcB) (hzb.add hcb)
  let w0 := multiplier (fun j => embedScalar n (sP j)) x
  let W := E*X
  have hwb : WeightedRows w W w0 := hx.multiplier_budget w X E hxb hE sP hEP
  have hW : 0 ≤ W := by dsimp [W,X,L]; positivity
  have hhwb : WeightedRows w (L*H*W) (h*w0) := hHb.mul hs hw hH hW hwb
  have hlast := hHb.mul hs hw hH (show 0 ≤ W+L*H*W by dsimp [L]; positivity)
    (hwb.add hhwb.mean_mode.neg)
  have he : L*H*(W+L*H*W) = markedBudgetConstant n H A C*G*D*E := by
    dsimp [W,X,cB,Z,L,markedBudgetConstant]
    ring
  rw [he] at hlast
  rw [show w0 + -(algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (mean (h*w0))) =
      w0-algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (mean (h*w0)) by rw [sub_eq_add_neg]] at hlast
  unfold normalizedMarkedVector
  exact hlast

end KAM.I.Coeff.Laurent

