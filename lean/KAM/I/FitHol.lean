import KAM.I.NewtonHol
import KAM.I.JetWiener
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Holomorphy of the weighted complex Wiener chart. -/
noncomputable section
namespace KAM.I.Fit
open Wiener (L1)
open Strip
variable {S : Set ℂ} {f : ℂ → Seq} {ρ s M : ℝ}

def chart (s : ℝ) (u : Seq) : L1 :=
  ∑' i : ℤ, lp.single (E := fun _ : ℤ => ℂ) 1 i ((Wiener.weight s i : ℂ) * u i)

theorem chart_coeff (s : ℝ) (a : L1) : chart s (Wiener.coeff (Wiener.weight s) a) = a := by
  unfold chart
  simp_rw [Wiener.mul_coeff (Wiener.weight_pos s)]
  exact (lp.hasSum_single (p := 1) (by simp) a).tsum_eq

theorem chart_norm (s : ℝ) {u : Seq} (hu : Wiener.Mem (Wiener.weight s) u) :
    ‖chart s u‖ = Wiener.size (Wiener.weight s) u := by
  have h := chart_coeff s (Wiener.pack (Wiener.weight_pos s) hu)
  rw [Wiener.coeff_pack] at h
  rw [h,Wiener.norm_pack]

theorem polynomial_loss (hs : 0 ≤ s) (hr : 0 < ρ) (i : ℤ) :
    Wiener.weight s i * (weight ρ i)⁻¹ ≤ (1+rate s (ρ/2)) * (weight (ρ/2) i)⁻¹ := by
  have hp : 0 < ρ/2 := by positivity
  have h : Wiener.weight s i ≤ (1 + rate s (ρ/2)) * weight (ρ/2) i := by
    rcases eq_or_ne i 0 with rfl|hi
    · have hn : 0 ≤ rate s (ρ/2) := by unfold rate; positivity
      simpa [Wiener.weight] using hn
    · have h1 : 1 ≤ |(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
      rw [Wiener.weight,max_eq_right h1]
      exact (power_loss hs hp i).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (weight_pos _ _).le)
  have hw : weight ρ i = weight (ρ/2) i * weight (ρ/2) i := by
    unfold weight
    rw [← Real.exp_add]
    congr 1
    ring
  apply (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (weight_pos ρ i).le)).trans
  rw [hw]
  have hw' := weight_pos (ρ/2) i
  exact le_of_eq (by field_simp)

theorem chart_hol (hs : 0 ≤ s) (hr : 0 < ρ) (ho : IsOpen S)
    (h : Newton.Hol S f) (b : Newton.Bound S ρ M f) :
    DifferentiableOn ℂ (fun z => chart s (f z)) S := by
  let g (i : ℤ) (z : ℂ) := lp.single (E := fun _ : ℤ => ℂ) 1 i
    ((Wiener.weight s i : ℂ) * f z i)
  have hd (i : ℤ) : DifferentiableOn ℂ (g i) S :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 1 i).differentiable.comp_differentiableOn
      ((h i).const_mul (Wiener.weight s i : ℂ))
  apply Complex.differentiableOn_tsum_of_summable_norm
    (((Newton.inverse_weight_sum (show 0 < ρ/2 by positivity)).mul_left
      (1+rate s (ρ/2))).mul_right M) hd ho
  intro i z hz
  have hm := (size_nonneg _ _).trans (b z hz).2
  unfold g
  rw [lp.norm_single (by simp),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Wiener.weight_pos _ _)]
  apply (mul_le_mul_of_nonneg_left (b.coeff z hz i) (Wiener.weight_pos _ _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (polynomial_loss hs hr i) hm

end KAM.I.Fit
