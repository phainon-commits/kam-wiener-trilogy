import KAM.III.ProfileTransition

/-! Transfer a weighted approximation on the output band to the profile bound. -/
noncomputable section
namespace KAM.III.Profile

theorem transition_transfer (p : Phase) (a f : ℤ → ℂ) (I J V : Finset ℤ)
    (hs : ∀ l ∈ I, ∀ n ∈ J, l-n ∈ V)
    {T x ε δ E : ℝ} (hT : 0 < T) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : 0 ≤ ε) (hδ : 0 ≤ δ) (hp : 2*Real.pi*p.cost/T ≤ (1+ε)*x)
    (ha : ∑ j ∈ V, ‖a j‖ ≤ 1+δ)
    (hE : ∑ l ∈ I, w l*‖f l-(∑ n ∈ J, unitCoeff (phaseExp p) n*a (l-n))‖ ≤ E) :
    (1-x)*(∑ l ∈ I, w l*‖f l‖) ≤ C T+(δ+ε+δ*ε)*mass+E := by
  let c := fun l => ∑ n ∈ J, unitCoeff (phaseExp p) n*a (l-n)
  have hr (l : ℤ) : w l*‖f l‖ ≤ w l*‖c l‖+w l*‖f l-c l‖ := by
    rw [← mul_add]
    have h := norm_add_le (c l) (f l-c l)
    rw [add_comm (c l),sub_add_cancel] at h
    exact mul_le_mul_of_nonneg_left h (weight_nonneg _)
  have hsum := Finset.sum_le_sum (s:=I) (fun l _ => hr l)
  rw [Finset.sum_add_distrib] at hsum
  refine (mul_le_mul_of_nonneg_left (hsum.trans (add_le_add le_rfl hE))
    (sub_nonneg.mpr hx')).trans ?_
  have hB := budgeted_convolution p a I J V hs hT hx hx' he hp ha
  have hBd : C T ≤ mass := C_le_mass hT
  have hδB := mul_le_mul_of_nonneg_left hBd hδ
  have hE' : 0 ≤ E := (Finset.sum_nonneg (fun l _ => mul_nonneg (weight_nonneg l) (norm_nonneg _))).trans hE
  have hxE : 0 ≤ x*E := mul_nonneg hx hE'
  change (1-x)*(∑ l ∈ I, w l*‖c l‖) ≤ _ at hB
  nlinarith only [hB,hδB,hxE]

end KAM.III.Profile

