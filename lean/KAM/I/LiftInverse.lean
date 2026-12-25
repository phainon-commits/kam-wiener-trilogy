import KAM.I.Lift

/-! Inverse reparameterization and centering for real lifts. -/
namespace KAM.I

/-- An order isomorphism inverse for the change of coordinates. -/
theorem inverse_change {w : ℝ → ℝ} (hc : Continuous w) (hp : Function.Periodic w 1)
    (hl : ∀ x y, |w x - w y| ≤ |x-y|/2) :
    ∃ φ : ℝ ≃o ℝ, (∀ x, φ x - w (φ x) = x) ∧ (∀ x, φ (x+1) = φ x + 1) ∧
      (∀ x y, |φ x - φ y| ≤ 2 * |x-y|) := by
  let f := fun x => x - w x
  have fc : Continuous f := continuous_id.sub hc
  have fm : StrictMono f := by
    intro x y hxy
    have he := (le_abs_self _).trans (hl y x)
    rw [abs_of_pos (sub_pos.mpr hxy)] at he
    unfold f
    linarith
  have fd (x : ℝ) : f (x+1) = f x + 1 := by
    unfold f
    rw [hp x]
    ring
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico zero_lt_one y (f 0)
    have hy : y + n • (1:ℝ) ∈ Set.Icc (f 0) (f 1) := by
      have h1 := fd 0
      rw [zero_add] at h1
      exact ⟨hn.1, h1.symm ▸ hn.2.le⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc zero_le_one fc.continuousOn hy
    refine ⟨x - n • (1:ℝ), ?_⟩
    have he := hp.sub_zsmul_eq (x := x) n
    unfold f at hx ⊢
    linarith
  let e := fm.orderIsoOfSurjective f onto
  have eq (x) : f (e.symm x) = x := e.apply_symm_apply _
  refine ⟨e.symm, eq, ?_, ?_⟩
  · intro x
    apply fm.injective
    rw [fd, eq, eq]
  intro x y
  have hx := eq x
  have hy := eq y
  unfold f at hx hy
  have ht := abs_add_le (x-y) (w (e.symm x) - w (e.symm y))
  rw [show x-y + (w (e.symm x) - w (e.symm y)) = e.symm x - e.symm y by linarith] at ht
  linarith [hl (e.symm x) (e.symm y)]

theorem center_lift {h : ℝ → ℝ} (hc : Continuous h)
    (hd : ∀ x, h (x + 1) = h x + 1) :
    let m := ∫ x in (0:ℝ)..1, h x - x
    (∫ x in (0:ℝ)..1, h (x-m) - x) = 0 := by
  intro m
  have hp : Function.Periodic (fun x => h x - x) 1 := by
    intro x
    simp only [hd, add_sub_add_right_eq_sub]
  have h₀ : Continuous (fun x => h x - x) := hc.sub continuous_id
  have h₁ : Continuous (fun x => h (x + -m) - (x + -m)) := h₀.comp
    (continuous_id.add continuous_const)
  have he : (fun x => h (x-m) - x) = fun x => h (x + -m) - (x + -m) - m := by
    funext x
    rw [sub_eq_add_neg x m]
    ring
  rw [he, intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), mean_shift h₀ hp, intervalIntegral.integral_const]
  simp [m]

end KAM.I
