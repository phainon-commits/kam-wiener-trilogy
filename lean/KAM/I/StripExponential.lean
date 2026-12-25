import KAM.I.StripPower
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The exponential series in Fourier coordinates. -/
noncomputable section
namespace KAM.I.Strip

def expTerm (f : Seq) (n : ℕ) : Seq := ((n.factorial : ℂ)⁻¹) • power f n

def expSeq (f : Seq) : Seq := series (expTerm f)

variable {ρ : ℝ} {f : Seq}

theorem Mem.exp_majorant (hf : Mem ρ f) (hρ : 0 ≤ ρ) :
    (∀ n, Mem ρ (expTerm f n)) ∧ (Summable fun n => size ρ (expTerm f n)) ∧
    (∑' n, size ρ (expTerm f n)) ≤ Real.exp (size ρ f) := by
  have he (n) := ((hf.power_bound hρ n).1.scale ((n.factorial:ℂ)⁻¹))
  have h (n) : size ρ (expTerm f n) ≤ size ρ f ^ n / n.factorial := by
    rw [expTerm, (he n).2, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hf.power_bound hρ n).2 (by positivity)
  have H := NormedSpace.expSeries_div_hasSum_exp (size ρ f)
  have hs := Summable.of_nonneg_of_le (fun n => size_nonneg ρ (expTerm f n)) h H.summable
  rw [Real.exp_eq_exp_ℝ]
  exact ⟨fun n => (he n).1, hs, (hs.tsum_le_tsum h H.summable).trans_eq H.tsum_eq⟩

theorem Mem.exp_bound (hf : Mem ρ f) (hρ : 0 ≤ ρ) :
    Mem ρ (expSeq f) ∧ size ρ (expSeq f) ≤ Real.exp (size ρ f) := by
  obtain ⟨hm, hs, hb⟩ := hf.exp_majorant hρ
  obtain ⟨h₁, h₂⟩ := series_bound hm hs
  exact ⟨h₁, h₂.trans hb⟩

theorem Mem.eval_exp (hf : Mem ρ f) {z : ℂ} (hz : |z.im| ≤ ρ) :
    eval (expSeq f) z = Complex.exp (eval f z) := by
  obtain ⟨hm, hs, _⟩ := hf.exp_majorant ((abs_nonneg _).trans hz)
  rw [expSeq, eval_series hm hs hz, Complex.exp_eq_exp_ℂ,
    ← (NormedSpace.expSeries_div_hasSum_exp (eval f z)).tsum_eq]
  apply tsum_congr
  intro n
  rw [expTerm, eval_scale, hf.eval_power hz, inv_mul_eq_div]

end KAM.I.Strip
