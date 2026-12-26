import KAM.III.RotationLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace KAM.III.History.Chord
open Set MeasureTheory intervalIntegral

def cellPhase (L X τ s : ℝ) (H ψ : ℝ → ℝ) (u : ℝ) :=
  L*(H (X+τ+ψ (u+s))-H (X+ψ u))

def cellSlope (X τ s : ℝ) (A dψ ψ : ℝ → ℝ) (u : ℝ) :=
  A (X+τ+ψ (u+s))*dψ (u+s)-A (X+ψ u)*dψ u

def chordLength (τ s : ℝ) (ψ : ℝ → ℝ) (u : ℝ) := τ+ψ (u+s)-ψ u

def curvatureAverage (b : ℝ → ℝ) (x δ : ℝ) :=
  (∫ y in x..x+δ, b y)/δ

def slopeCorrection (dψ : ℝ → ℝ) (u s δ : ℝ) :=
  -(Real.log (dψ (u+s))-Real.log (dψ u))/δ

theorem cellPhase_deriv {H ψ A dψ : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (A x) x)
    (hψ : ∀ x, HasDerivAt ψ (dψ x) x) (L X τ s u : ℝ) :
    HasDerivAt (cellPhase L X τ s H ψ) (L*cellSlope X τ s A dψ ψ u) u := by
  have hh := (hψ (u+s)).comp u ((hasDerivAt_id u).add_const s)
  have hl := (hH (X+τ+ψ (u+s))).comp u (hh.const_add (X+τ))
  have hr := (hH (X+ψ u)).comp u ((hψ u).const_add X)
  change HasDerivAt (fun t : ℝ => L*(H (X+τ+ψ (t+s))-H (X+ψ t))) _ u
  simpa only [cellSlope,Function.comp_apply,id_eq,mul_one,Pi.sub_apply] using
    (hl.sub hr).const_mul L

theorem log_ratio_integral {A b : ℝ → ℝ} (_hA : ∀ x, 0 < A x) (hb : Continuous b)
    (hlog : ∀ x, HasDerivAt (fun y => Real.log (A y)) (b x) x) (x δ : ℝ) :
    ∫ y in x..x+δ, b y = Real.log (A (x+δ))-Real.log (A x) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hlog z) (hb.intervalIntegrable _ _)

theorem slope_exact {A b ψ dψ : ℝ → ℝ}
    (hA : ∀ x, 0 < A x) (hψ : ∀ x, 0 < dψ x) (hb : Continuous b)
    (hlog : ∀ x, HasDerivAt (fun y => Real.log (A y)) (b x) x)
    (X τ s u : ℝ) {δ : ℝ} (hδ : δ=chordLength τ s ψ u) (hnδ : δ ≠ 0) :
    let x := X+ψ u
    cellSlope X τ s A dψ ψ u =
      A x*dψ u*(Real.exp (δ*(curvatureAverage b x δ-slopeCorrection dψ u s δ))-1) := by
  let x := X+ψ u
  have he : x+δ=X+τ+ψ (u+s) := by rw [hδ]; unfold x chordLength; ring
  have hphase : δ*(curvatureAverage b x δ-slopeCorrection dψ u s δ)=
      (Real.log (A (x+δ))-Real.log (A x))+
      (Real.log (dψ (u+s))-Real.log (dψ u)) := by
    unfold curvatureAverage slopeCorrection
    rw [log_ratio_integral hA hb hlog]
    field_simp [hnδ]
    <;> ring
  change cellSlope X τ s A dψ ψ u = A x*dψ u*(Real.exp (δ*(curvatureAverage b x δ-slopeCorrection dψ u s δ))-1)
  rw [hphase,Real.exp_add,Real.exp_sub,Real.exp_sub,
    Real.exp_log (hA (x+δ)),Real.exp_log (hA x),Real.exp_log (hψ (u+s)),Real.exp_log (hψ u)]
  unfold cellSlope
  rw [← he]
  change A (x+δ)*dψ (u+s)-A x*dψ u = _
  field_simp [(hA x).ne',(hψ u).ne']

theorem shift_deriv {A B ψ dψ ddψ : ℝ → ℝ}
    (hA : ∀ x, HasDerivAt A (B x) x) (hψ : ∀ x, HasDerivAt ψ (dψ x) x)
    (hdd : ∀ x, HasDerivAt dψ (ddψ x) x) (X τ u s : ℝ) :
    HasDerivAt (fun x => cellSlope X τ x A dψ ψ u)
      (B (X+τ+ψ (u+s))*(dψ (u+s))^2+A (X+τ+ψ (u+s))*ddψ (u+s)) s := by
  have hi := (hasDerivAt_id s).const_add u
  have hh := (hψ (u+s)).comp s hi
  have h₁ := (hA (X+τ+ψ (u+s))).comp s (hh.const_add (X+τ))
  have h₂ := (hdd (u+s)).comp s hi
  have he := (h₁.mul h₂).sub_const (A (X+ψ u)*dψ u)
  simpa only [cellSlope,Function.comp_apply,id_eq,mul_one,pow_two,mul_assoc,Pi.mul_apply] using he

theorem slope_increase {A B ψ dψ ddψ : ℝ → ℝ} {I : Set ℝ}
    (hA : ∀ x, HasDerivAt A (B x) x) (hψ : ∀ x, HasDerivAt ψ (dψ x) x)
    (hdd : ∀ x, HasDerivAt dψ (ddψ x) x) (hI : Convex ℝ I)
    {a K K' ε : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') {X τ u : ℝ}
    (hmin : ∀ s ∈ I, a ≤ A (X+τ+ψ (u+s)))
    (hcurv : ∀ s ∈ I, 0 ≤ ddψ (u+s) ∧ ε+K*(K')^2 ≤ a*ddψ (u+s))
    (hB : ∀ s ∈ I, |B (X+τ+ψ (u+s))| ≤ K)
    (hdψ : ∀ s ∈ I, |dψ (u+s)| ≤ K') {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    ε*(t-s) ≤ cellSlope X τ t A dψ ψ u-cellSlope X τ s A dψ ψ u := by
  let g : ℝ → ℝ := fun x => cellSlope X τ x A dψ ψ u-ε*x
  have hg (x : ℝ) : HasDerivAt g
      (B (X+τ+ψ (u+x))*(dψ (u+x))^2+A (X+τ+ψ (u+x))*ddψ (u+x)-ε) x := by
    have h := shift_deriv hA hψ hdd X τ u x
    change HasDerivAt ((fun t : ℝ => cellSlope X τ t A dψ ψ u)-(fun t : ℝ => ε*t)) _ x
    simpa only [mul_one,id_eq] using h.sub ((hasDerivAt_id x).const_mul ε)
  have hh (s : ℝ) (hs : s ∈ I) :
      0 ≤ B (X+τ+ψ (u+s))*(dψ (u+s))^2+A (X+τ+ψ (u+s))*ddψ (u+s)-ε := by
    have h₁ := (hcurv s hs).2.trans
      (mul_le_mul_of_nonneg_right (hmin s hs) (hcurv s hs).1)
    have h₂ : -K*(K')^2 ≤ B (X+τ+ψ (u+s))*(dψ (u+s))^2 := by
      have hB' : -K ≤ B (X+τ+ψ (u+s)) := (abs_le.mp (hB s hs)).1
      have hdψ' := pow_le_pow_left₀ (abs_nonneg _) (hdψ s hs) 2
      rw [sq_abs] at hdψ'
      have ha := mul_le_mul_of_nonneg_right hB' (sq_nonneg (dψ (u+s)))
      exact (mul_le_mul_of_nonpos_left hdψ' (neg_nonpos.mpr hK)).trans ha
    linarith only [h₁,h₂]
  have hm : MonotoneOn g I := monotoneOn_of_deriv_nonneg hI
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hg x).deriv]; exact hh x (interior_subset hx))
  have hst' := hm hs ht hst
  unfold g at hst'
  linarith only [hst']

end KAM.III.History.Chord
