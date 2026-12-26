import KAM.III.PairLoudPeriodicBudget

noncomputable section
namespace KAM.III.History.Loud
open Filter

variable {ι : Type*} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative scale for a family of periodic profiles with growing reference frequency. -/
def ProfilePower (l : Filter ι) (U : ι → ℝ) (f : ι → E → F) (w : ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, IteratedBudget n (C*(U i)^w) (f i)

def ScalarPower (l : Filter ι) (U : ι → ℝ) (a : ι → ℝ) (w : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, |a i| ≤ C*(U i)^w

theorem ScalarPower.eventually_small {l : Filter ι} {U a : ι → ℝ} {w t : ℝ}
    (hU : Tendsto U l atTop) (ha : ScalarPower l U a w) (hw : w < 0) (ht : 0 < t) :
    ∀ᶠ i in l, |a i| ≤ t := by
  obtain ⟨C,hC,h⟩ := ha
  have H := ((tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp hU).const_mul C
  rw [mul_zero] at H
  have H' := H.eventually_le_const ht
  filter_upwards [h,H'] with i h h'
  exact h.trans (by simpa only [Function.comp_apply,neg_neg] using h')

theorem ScalarPower.constant {l : Filter ι} {U : ι → ℝ} (c : ℝ) :
    ScalarPower l U (fun _ => c) 0 := ⟨|c|,abs_nonneg _,Eventually.of_forall (fun _ => by simp)⟩

theorem ScalarPower.abs {l : Filter ι} {U a : ι → ℝ} {w : ℝ} (h : ScalarPower l U a w) :
    ScalarPower l U (fun i => |a i|) w := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.mono (fun _ hh => by simpa only [abs_abs] using hh)⟩

theorem ScalarPower.mul {l : Filter ι} {U a b : ι → ℝ} {v w : ℝ}
    (hU : ∀ᶠ i in l, 0 < U i)
    (ha : ScalarPower l U a v) (hb : ScalarPower l U b w) :
    ScalarPower l U (fun i => a i*b i) (v+w) := by
  obtain ⟨A,hA,hAa⟩ := ha
  obtain ⟨B,hB,hBb⟩ := hb
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  filter_upwards [hU,hAa,hBb] with i hU ha hb
  rw [abs_mul,Real.rpow_add hU]
  exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem ScalarPower.inv {l : Filter ι} {U a : ι → ℝ} {v : ℝ}
    (hU : ∀ᶠ i in l, 0 < U i) {A : ℝ} (hA : 0 < A)
    (ha : ∀ᶠ i in l, A*(U i)^v ≤ |a i|) :
    ScalarPower l U (fun i => (a i)⁻¹) (-v) := by
  refine ⟨A⁻¹,inv_nonneg.mpr hA.le,?_⟩
  filter_upwards [hU,ha] with i hU ha
  rw [abs_inv,Real.rpow_neg hU.le,← mul_inv]
  exact inv_anti₀ (mul_pos hA (Real.rpow_pos_of_pos hU _)) ha

theorem ProfilePower.weaken {l : Filter ι} {U : ι → ℝ} {f : ι → E → F} {a b : ℝ}
    (hU : ∀ᶠ i in l, 1 ≤ U i) (hf : ProfilePower l U f a) (hab : a ≤ b) :
    ProfilePower l U f b := by
  intro n
  obtain ⟨C,hC,h⟩ := hf n
  exact ⟨C,hC,(h.and hU).mono fun _ hi => hi.1.mono
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hi.2 hab) hC)⟩

theorem ProfilePower.add {l : Filter ι} {U : ι → ℝ} {f g : ι → E → F} {a : ℝ}
    (hf : ProfilePower l U f a) (hg : ProfilePower l U g a) :
    ProfilePower l U (fun i => f i+g i) a := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf n
  obtain ⟨B,hB,hb⟩ := hg n
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with i ha hb
  simpa only [add_mul] using ha.add hb

theorem ProfilePower.sub {l : Filter ι} {U : ι → ℝ} {f g : ι → E → F} {a : ℝ}
    (hf : ProfilePower l U f a) (hg : ProfilePower l U g a) :
    ProfilePower l U (fun i => f i-g i) a := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf n
  obtain ⟨B,hB,hb⟩ := hg n
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with i ha hb
  simpa only [add_mul] using ha.sub hb

theorem ProfilePower.const_smul {l : Filter ι} {U a : ι → ℝ} {f : ι → E → F} {v w : ℝ}
    (hU : ∀ᶠ i in l, 0 < U i)
    (ha : ScalarPower l U a v) (hf : ProfilePower l U f w) :
    ProfilePower l U (fun i x => a i • f i x) (v+w) := by
  intro n
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hf n
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  filter_upwards [hU,ha,hb] with i hU ha hb
  apply (hb.const_smul _).mono
  rw [Real.rpow_add hU]
  exact (mul_le_mul_of_nonneg_right ha hb.nonneg).trans_eq (by ring)

theorem ProfilePower.smul {l : Filter ι} {U : ι → ℝ} {f : ι → E → ℝ} {g : ι → E → F} {v w : ℝ}
    (hU : ∀ᶠ i in l, 0 < U i)
    (hf : ProfilePower l U f v) (hg : ProfilePower l U g w) :
    ProfilePower l U (fun i x => f i x • g i x) (v+w) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf n
  obtain ⟨B,hB,hb⟩ := hg n
  refine ⟨binomBudget n*A*B,mul_nonneg (mul_nonneg (binomBudget_nonneg n) hA) hB,?_⟩
  filter_upwards [hU,ha,hb] with i hU ha hb
  exact (ha.smul hb).mono (le_of_eq (by rw [Real.rpow_add hU]; ring))

end KAM.III.History.Loud
