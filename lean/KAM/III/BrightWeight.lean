import KAM.III.BrightCutoff
import KAM.III.LedgerRationalA

/-! A single real weight for the layer, in the physical coordinate. -/
noncomputable section
namespace KAM.III.Bright
open Set

def layerThreshold (P w : ℝ) : ℝ := P^(0.5-rationalA+w)

def weight (g : ℝ → ℝ) (T : ℝ) (u : ℝ) : ℝ := χ (g u/T)-χ (g u/(2*T))

def weightDeriv (g dg : ℝ → ℝ) (T : ℝ) (u : ℝ) : ℝ :=
  deriv χ (g u/T)*(dg u/T)-deriv χ (g u/(2*T))*(dg u/(2*T))

theorem weight_range (g : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (u : ℝ) :
    weight g T u ∈ Icc (0:ℝ) 1 := by
  have hm : χ (g u/(2*T)) ≤ χ (g u/T) := cutoff_abs_mono (by
    rw [abs_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*T),abs_of_pos hT]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hT (by linarith))
  exact ⟨sub_nonneg.mpr hm,by unfold weight; linarith [(cutoff_range (g u/T)).2,(cutoff_range (g u/(2*T))).1]⟩

theorem weight_support (g : ℝ → ℝ) {T : ℝ} (hT : 0 < T) {u : ℝ}
    (hu : weight g T u ≠ 0) : 2*T < |g u| ∧ |g u| < 6*T := by
  have h₂T : 0 < 2*T := by positivity
  constructor
  · by_contra! hh
    have h₁ : |g u/T| ≤ 2 := by rw [abs_div,abs_of_pos hT]; exact (div_le_iff₀ hT).2 hh
    have h₂ : |g u/(2*T)| ≤ 2 := by
      rw [abs_div,abs_of_pos h₂T]
      exact (div_le_iff₀ h₂T).2 (by linarith)
    exact hu (by simp only [weight,cutoff_zero h₁,cutoff_zero h₂,sub_self])
  · by_contra! hh
    have h₁ : 3 ≤ |g u/T| := by rw [abs_div,abs_of_pos hT]; exact (le_div_iff₀ hT).2 (by linarith)
    have h₂ : 3 ≤ |g u/(2*T)| := by rw [abs_div,abs_of_pos h₂T]; exact (le_div_iff₀ h₂T).2 (by linarith)
    exact hu (by simp only [weight,cutoff_one h₁,cutoff_one h₂,sub_self])

theorem weight_hasDeriv {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (T u : ℝ) : HasDerivAt (weight g T) (weightDeriv g dg T u) u :=
  ((cutoff_hasDeriv _).comp u ((hg u).div_const T)).sub
    ((cutoff_hasDeriv _).comp u ((hg u).div_const (2*T)))

theorem weightDeriv_bound {g dg : ℝ → ℝ} {K T : ℝ} (hK : 0 ≤ K) (hT : 0 < T)
    (hχ : ∀ x, |deriv χ x| ≤ K) (u : ℝ) :
    |weightDeriv g dg T u| ≤ (2*K/T)*|dg u| := by
  have h₂T : 0 < 2*T := by positivity
  unfold weightDeriv
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_div,abs_of_pos hT,abs_of_pos h₂T]
  have h₁ := mul_le_mul_of_nonneg_right (hχ (g u/T)) (div_nonneg (abs_nonneg (dg u)) hT.le)
  have h₂ := mul_le_mul_of_nonneg_right (hχ (g u/(2*T))) (div_nonneg (abs_nonneg (dg u)) h₂T.le)
  apply (add_le_add h₁ h₂).trans
  have h₃ := div_le_div_of_nonneg_left (abs_nonneg (dg u)) hT (by linarith : T ≤ 2*T)
  calc
    _ ≤ K*(|dg u|/T)+K*(|dg u|/T) := add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ hK)
    _ = _ := by ring

theorem weight_regular {g dg : ℝ → ℝ} {K T G : ℝ} (hK : 0 ≤ K) (hT : 0 < T) (hG : 0 ≤ G)
    (hχ : ∀ x, |deriv χ x| ≤ K) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : Continuous dg) (hgd : ∀ x, |dg x| ≤ G) : Cells.Weight (weight g T) ((2*K/T)*G) := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have he : deriv (weight g T) = weightDeriv g dg T :=
    funext fun x => (weight_hasDeriv hg T x).deriv
  refine ⟨by positivity,fun x => ?_,fun x => (weight_hasDeriv hg T x).differentiableAt,?_,?_⟩
  · exact abs_le.mpr ⟨by linarith [(weight_range g hT x).1],(weight_range g hT x).2⟩
  · rw [he]
    exact ((cutoff_deriv_continuous.comp (hc.div_const T)).mul (hdg.div_const T)).sub
      ((cutoff_deriv_continuous.comp (hc.div_const (2*T))).mul (hdg.div_const (2*T)))
  · intro x
    rw [he]
    exact (weightDeriv_bound hK hT hχ x).trans (mul_le_mul_of_nonneg_left (hgd x) (by positivity))

end KAM.III.Bright
