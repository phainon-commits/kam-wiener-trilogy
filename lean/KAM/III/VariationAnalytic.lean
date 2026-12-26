import KAM.III.VariationTaylor
import KAM.III.VariationChord

/-! Ordered variation for a two-input mask acting on a function that has
an analytic approximant with value and derivative errors. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton
open Set

theorem analytic_cutoff_variation {f : Strip.Seq} {ρ a b T Kx Kq E₀ E₁ : ℝ}
    {q q' : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hρ : 0 < ρ) (hf : Mem ρ f) (hab : a ≤ b)
    (hT : 0 ≤ T) (hKx : 0 ≤ Kx) (hKq : 0 ≤ Kq) (hE₁ : 0 ≤ E₁)
    (hd : ∀ x ∈ Icc a b, HasDerivAt q (q' x) x)
    (he₀ : ∀ x ∈ Icc a b, |q x-(eval f x).re| ≤ E₀)
    (he₁ : ∀ x ∈ Icc a b, |q' x-(eval (D f) x).re| ≤ E₁)
    (degree blocks : ℕ) (hblock : b-a ≤ (blocks:ℝ)*(ρ/4))
    (hw : ∀ x ∈ Icc a b, ∀ z, T-(E₀+(1/2:ℝ)^degree*size ρ f) ≤ |z| → w x z = 0)
    (hW : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v z,
      |v| ≤ T+(E₀+(1/2:ℝ)^degree*size ρ f) →
      |z| ≤ T+(E₀+(1/2:ℝ)^degree*size ρ f) →
      |w x v-w y z| ≤ Kx*|x-y|+Kq*|v-z|)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    partitionVariation (fun x => w x (q x)) n u ≤
      (blocks:ℝ)*((2*Kq*T)*(degree+1)) +
        (Kx+Kq*(E₁+(4/ρ)*(1/2:ℝ)^degree*size ρ f))*(b-a) := by
  let E := E₀+(1/2:ℝ)^degree*size ρ f
  let Ke := E₁+(4/ρ)*(1/2:ℝ)^degree*size ρ f
  have hKe : 0 ≤ Ke := add_nonneg hE₁ (mul_nonneg (by positivity) (size_nonneg _ _))
  apply partitionVariation_uniform (show 0 < ρ/4 by positivity) (by positivity) _ hab hblock _ u hum hus
  intro l h hl hh hlh hwidth m v hvm hvs
  let p := localTaylor f l (degree+1)
  let e := fun x => q x-p.eval x
  have hsub : Icc l h ⊆ Icc a b := Icc_subset_Icc hl hh
  have he (x : ℝ) (hx : x ∈ Icc l h) : |e x| ≤ E := by
    have hx' : |x-l| ≤ ρ/4 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
    have ht := (localTaylor_C1 hf hρ hx' degree).1
    exact (abs_sub_le _ _ _).trans (add_le_add (he₀ x (hsub hx)) ht)
  have hder (x : ℝ) (hx : x ∈ Icc l h) :
      HasDerivWithinAt e (q' x-p.derivative.eval x) (Icc l h) x :=
    ((hd x (hsub hx)).sub (polyEval_hasDerivAt p x)).hasDerivWithinAt
  have hder' (x : ℝ) (hx : x ∈ Icc l h) : ‖q' x-p.derivative.eval x‖ ≤ Ke := by
    have hx' : |x-l| ≤ ρ/4 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
    have ht := (localTaylor_C1 hf hρ hx' degree).2
    rw [Real.norm_eq_abs]
    exact (abs_sub_le _ _ _).trans (add_le_add (he₁ x (hsub hx)) ht)
  have hLip (x : ℝ) (hx : x ∈ Icc l h) (y : ℝ) (hy : y ∈ Icc l h) :
      |e x-e y| ≤ Ke*|x-y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc l h).norm_image_sub_le_of_norm_hasDerivWithin_le hder hder' hy hx
  have ht := cutoff_variation_polynomial (p := p) (n := m) hlh hT hKx hKq hKe he hLip
    (fun x hx => hw x (hsub hx)) (fun x hx y hy => hW x (hsub hx) y (hsub hy)) hvm hvs
  have hp (x : ℝ) : p.eval x + e x = q x := by dsimp [e]; ring
  simp_rw [hp] at ht
  exact ht.trans (by gcongr; exact_mod_cast localTaylor_degree f l degree)

end KAM.III


