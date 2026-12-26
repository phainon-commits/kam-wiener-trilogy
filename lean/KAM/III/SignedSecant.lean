import KAM.III.SignedProxy
import KAM.III.SignedGridCount

noncomputable section
namespace KAM.III
open Set

theorem signed_secant {f d : ℝ → ℝ} {x y l h : ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc x y, l ≤ d t ∧ d t ≤ h) :
    l*(y-x) ≤ f y-f x ∧ f y-f x ≤ h*(y-x) := by
  rcases eq_or_lt_of_le hxy with he|hlt
  · subst y
    simp
  have hC : ContinuousOn f (Icc x y) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope f hlt hC
    (fun t ht => (hf t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have hd' := hd c (Ioo_subset_Icc_self hc)
  rw [(hf c (Ioo_subset_Icc_self hc)).deriv] at hc'
  have he := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc'.symm
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right hd'.1 (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right hd'.2 (sub_nonneg.mpr hxy)⟩

theorem signed_grid_proxy_of_deriv {G D : ℝ → ℝ} {a b U V W X₀ : ℝ} {s : Finset ℤ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 ≤ W)
    (hX : ∀ i ∈ s, (i:ℝ)/U+X₀ ∈ Icc a b)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (D x) x)
    (hD : (∀ x ∈ Icc a b, V ≤ D x ∧ D x ≤ W) ∨
      (∀ x ∈ Icc a b, -W ≤ D x ∧ D x ≤ -V)) :
    GridProxy (fun i => G ((i:ℝ)/U+X₀)) s U V W := by
  let X := fun i : ℤ => (i:ℝ)/U+X₀
  have H (i : ℤ) (hi : i ∈ s) (j : ℤ) (hj : j ∈ s) (hij : j ≤ i) :
      V*(|(i:ℝ)-j|/U) ≤ |G (X i)-G (X j)| ∧ |G (X i)-G (X j)| ≤ W*(|(i:ℝ)-j|/U) := by
    have hij' : (j:ℝ) ≤ i := Int.cast_le.mpr hij
    have hXij : X j ≤ X i := add_le_add_left (div_le_div_of_nonneg_right hij' hU.le) _
    have hsub : Icc (X j) (X i) ⊆ Icc a b := fun t ht =>
      ⟨(hX j hj).1.trans ht.1,ht.2.trans (hX i hi).2⟩
    have he : |(i:ℝ)-j|/U = X i-X j := by
      rw [abs_of_nonneg (sub_nonneg.mpr hij')]
      dsimp [X]
      ring
    rw [he]
    rcases hD with hD|hD
    · have hs := signed_secant hXij (fun t ht => hG t (hsub ht)) (fun t ht => hD t (hsub ht))
      rw [abs_of_nonneg ((mul_nonneg hV.le (sub_nonneg.mpr hXij)).trans hs.1)]
      exact hs
    · have hs := signed_secant hXij (fun t ht => hG t (hsub ht)) (fun t ht => hD t (hsub ht))
      rw [abs_of_nonpos (hs.2.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hV.le)
        (sub_nonneg.mpr hXij)))]
      constructor <;> linarith only [hs.1,hs.2]
  have H' (i : ℤ) (hi : i ∈ s) (j : ℤ) (hj : j ∈ s) :
      V*(|(i:ℝ)-j|/U) ≤ |G (X i)-G (X j)| ∧ |G (X i)-G (X j)| ≤ W*(|(i:ℝ)-j|/U) := by
    rcases le_total j i with hij|hji
    · exact H i hi j hj hij
    · simpa only [abs_sub_comm (j:ℝ) i,abs_sub_comm (G (X j)) (G (X i))] using H j hj i hi hji
  exact ⟨hU,hV,hW,fun i hi j hj => (H' i hi j hj).1,fun i hi j hj => (H' i hi j hj).2⟩

theorem chordExp_secant {δ s t : ℝ} (hδ : 0 < δ)
    (hst : s ≤ t) (hs : -1 ≤ δ*s) (ht : δ*t ≤ 1) :
    Real.exp (-1)*(t-s) ≤ chordExp δ t-chordExp δ s ∧
      chordExp δ t-chordExp δ s ≤ Real.exp 1*(t-s) := by
  refine signed_secant hst (fun u _ => hasDerivAt_chordExp hδ.ne') (fun u hu => ?_)
  exact ⟨Real.exp_le_exp.mpr (hs.trans (mul_le_mul_of_nonneg_left hu.1 hδ.le)),
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hu.2 hδ.le).trans ht)⟩

theorem chordExp_lipschitz {δ s t : ℝ} (hδ : 0 < δ)
    (hs : |δ*s| ≤ 1) (ht : |δ*t| ≤ 1) :
    |chordExp δ t-chordExp δ s| ≤ Real.exp 1*|t-s| := by
  rcases le_total s t with h|h
  · have H := chordExp_secant hδ h (abs_le.mp hs).1 (abs_le.mp ht).2
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg
      ((mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h)).trans H.1)]
    exact H.2
  · rw [abs_sub_comm (chordExp δ t),abs_sub_comm t]
    have H := chordExp_secant hδ h (abs_le.mp ht).1 (abs_le.mp hs).2
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg
      ((mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h)).trans H.1)]
    exact H.2

theorem signed_phase_accuracy {A b : ℝ → ℝ} {Λ δ B θ x K η : ℝ}
    (hδ : 0 < δ) (hB : |δ*B| ≤ 1) (hb : |δ*b x| ≤ 1)
    (hΛ : 0 ≤ Λ) (hA : |signedDifference θ A x| ≤ K)
    (hη : |b x-B| ≤ η) :
    |Λ*signedDifference θ A x*(chordExp δ (b x)-chordExp δ B)| ≤ Λ*K*(Real.exp 1*η) := by
  rw [abs_mul,abs_mul,abs_of_nonneg hΛ]
  have hk := (abs_nonneg _).trans hA
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA hΛ)
    ((chordExp_lipschitz hδ hB hb).trans (mul_le_mul_of_nonneg_left hη (Real.exp_pos _).le))
    (abs_nonneg _) (mul_nonneg hΛ hk)

end KAM.III
