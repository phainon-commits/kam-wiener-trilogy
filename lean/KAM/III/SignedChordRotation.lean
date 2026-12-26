import KAM.III.RotationTheorem
import KAM.III.SignedSecant
import KAM.III.VariationChord

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

theorem signed_logSlope_periodic (u : Strip.Seq) : Function.Periodic (logSlope u) 1 := by
  intro x
  unfold logSlope physicalSlope
  simp only [Complex.ofReal_add,Complex.ofReal_one,eval_periodic]

theorem signed_logCurvature_periodic (u : Strip.Seq) : Function.Periodic (logCurvature u) 1 := by
  intro x
  unfold logCurvature slopeDerivative physicalSlope
  simp only [Complex.ofReal_add,Complex.ofReal_one,eval_periodic]

theorem signed_deriv_periodic {f : ℝ → ℝ} (h : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro x
  have he : (fun t => f (t+1))=f := funext h
  rw [← deriv_comp_add_const,he]

theorem signed_chord_mv {F d : ℝ → ℝ} {x δ E : ℝ} (hδ : 0 < δ)
    (hF : ∀ t ∈ Icc x (x+δ), HasDerivAt F (d t) t) (hE : ∀ t ∈ Icc x (x+δ), |d t| ≤ E) :
    |(F (x+δ)-F x)/δ| ≤ E := by
  have H := signed_secant (show x ≤ x+δ by linarith) hF
    (fun t ht => abs_le.mp (hE t ht))
  rw [add_sub_cancel_left] at H
  rw [abs_div,abs_of_pos hδ,div_le_iff₀ hδ]
  exact abs_le.mpr ⟨by linarith [H.1],H.2⟩

theorem shift_bound_from_rotation {f : ℝ → ℝ} {ω θ K E : ℝ} {ℓ k : ℤ}
    (hper : Function.Periodic f 1)
    (hL : ∀ x y, |f x-f y| ≤ K*|x-y|)
    (h : ∀ x, |signedDifference ((ℓ:ℝ)*ω) f x| ≤ E) (x : ℝ) :
    |signedDifference θ f x| ≤ E+K*|θ-((ℓ:ℝ)*ω-k)| := by
  have hshift := hper.int_mul k (x+((ℓ:ℝ)*ω-k))
  rw [mul_one,show x+((ℓ:ℝ)*ω-k)+(k:ℝ)=x+(ℓ:ℝ)*ω by ring] at hshift
  have he := hL (x+θ) (x+((ℓ:ℝ)*ω-k))
  rw [← hshift,add_sub_add_left_eq_sub] at he
  unfold signedDifference at h ⊢
  exact (abs_sub_le _ _ _).trans ((add_le_add he (h x)).trans_eq (add_comm _ _))

theorem signed_chord_rotation {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hN₀ : 0 < N) (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {θ δ K₀ K₁ : ℝ} (hδ : 0 < δ) (ℓ k : ℤ)
    (hK₀ : ∀ x y,
      |(logCurvature (axisPrefix ω f H) x-logCurvature (axisPrefix ω f N) x)-
        (logCurvature (axisPrefix ω f H) y-logCurvature (axisPrefix ω f N) y)| ≤ K₀*|x-y|)
    (hK₁ : ∀ x y,
      |deriv (fun t => logCurvature (axisPrefix ω f H) t-logCurvature (axisPrefix ω f N) t) x-
        deriv (fun t => logCurvature (axisPrefix ω f H) t-logCurvature (axisPrefix ω f N) t) y| ≤ K₁*|x-y|)
    (x : ℝ) :
    let U := axisPrefix ω f H
    let V := axisPrefix ω f N
    let E (s : ℝ) (K : ℝ) := |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^s+
      K*|θ-((ℓ:ℝ)*ω-k)|
    |signedDifference θ (chordLog U δ) x-signedDifference θ (chordLog V δ) x| ≤ E (3-r) K₀ ∧
      |signedDifference θ (chordCurvature U δ) x-signedDifference θ (chordCurvature V δ) x| ≤ E (4-r) K₁ := by
  let U := axisPrefix ω f H
  let V := axisPrefix ω f N
  let F₀ := fun x => logSlope U x-logSlope V x
  let F₁ := fun x => logCurvature U x-logCurvature V x
  let F₂ := deriv F₁
  have hUρ : 0 < (1/32:ℝ)/H := by have := hN₀.trans_le hNH; positivity
  have hVρ : 0 < (1/32:ℝ)/N := by positivity
  have hU := (finite_prefix reg hw le_rfl (hN₀.trans_le hNH)
    ((Wiener.proj_norm _ _).trans hf) (proj_embed (le_refl H) f)).1
  have hV := (finite_prefix reg hw le_rfl hN₀
    ((Wiener.proj_norm _ _).trans hf) (proj_embed (le_refl N) f)).1
  have h₀ (x : ℝ) : HasDerivAt F₀ (F₁ x) x :=
    (logSlope_hasDeriv hU hUρ x).sub (logSlope_hasDeriv hV hVρ x)
  have hdiffU (x : ℝ) : DifferentiableAt ℝ (logCurvature U) x := by
    have H := physicalCurvatureJet_hasDeriv (u := U) (k := 0) hUρ hU.deriv
      ((by norm_num : (0:ℝ) < 1/2).trans_le (physicalSlope_ge hU hUρ.le x)) (by norm_num)
    have hE : physicalCurvatureJet U 0=logCurvature U :=
      funext (physicalCurvatureJet_zero hU.deriv hUρ.le)
    rw [← hE]
    exact H.differentiableAt
  have hdiffV (x : ℝ) : DifferentiableAt ℝ (logCurvature V) x := by
    have H := physicalCurvatureJet_hasDeriv (u := V) (k := 0) hVρ hV.deriv
      ((by norm_num : (0:ℝ) < 1/2).trans_le (physicalSlope_ge hV hVρ.le x)) (by norm_num)
    have hE : physicalCurvatureJet V 0=logCurvature V :=
      funext (physicalCurvatureJet_zero hV.deriv hVρ.le)
    rw [← hE]
    exact H.differentiableAt
  have h₁ (x : ℝ) : HasDerivAt F₁ (F₂ x) x :=
    ((hdiffU x).sub (hdiffV x)).hasDerivAt
  have hF₁ : Function.Periodic F₁ 1 := (signed_logCurvature_periodic U).sub (signed_logCurvature_periodic V)
  have hF₂ : Function.Periodic F₂ 1 := signed_deriv_periodic hF₁
  have hDer {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) (θ x : ℝ) :
      HasDerivAt (signedDifference θ g) (signedDifference θ g' x) x := by
    have H := ((hd (x+θ)).comp x ((hasDerivAt_id x).add_const θ)).sub (hd x)
    change HasDerivAt (signedDifference θ g) (g' (x+θ)*1-g' x) x at H
    simpa only [mul_one,signedDifference] using H
  have hR₀ (y : ℝ) : |signedDifference ((ℓ:ℝ)*ω) F₁ y| ≤
      |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^(3-r) :=
    (paper_rotation_physical h reg j hR hN hN₀ hH hNH hf hsmall ℓ y).1
  have hR₁ (y : ℝ) : |signedDifference ((ℓ:ℝ)*ω) F₂ y| ≤
      |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^(4-r) := by
    have H := (paper_rotation_physical h reg j hR hN hN₀ hH hNH hf hsmall ℓ y).2
    change |deriv (signedDifference ((ℓ:ℝ)*ω) F₁) y| ≤ _ at H
    rwa [(hDer h₁ ((ℓ:ℝ)*ω) y).deriv] at H
  have hB₀ := signed_chord_mv (x := x) hδ (fun t _ => hDer h₀ θ t)
    (fun t _ => shift_bound_from_rotation (k := k) hF₁ hK₀ hR₀ t)
  have hB₁ := signed_chord_mv (x := x) hδ (fun t _ => hDer h₁ θ t)
    (fun t _ => shift_bound_from_rotation (k := k) hF₂ hK₁ hR₁ t)
  have he₀ : signedDifference θ (chordLog U δ) x-signedDifference θ (chordLog V δ) x=
      (signedDifference θ F₀ (x+δ)-signedDifference θ F₀ x)/δ := by
    dsimp [signedDifference,chordLog,F₀]
    simp only [add_comm,add_left_comm]
    ring_nf
  have he₁ : signedDifference θ (chordCurvature U δ) x-signedDifference θ (chordCurvature V δ) x=
      (signedDifference θ F₁ (x+δ)-signedDifference θ F₁ x)/δ := by
    dsimp [signedDifference,chordCurvature,F₁]
    simp only [add_comm,add_left_comm]
    ring_nf
  change |signedDifference θ (chordLog U δ) x-signedDifference θ (chordLog V δ) x| ≤ _ ∧
    |signedDifference θ (chordCurvature U δ) x-signedDifference θ (chordCurvature V δ) x| ≤ _
  rw [he₀,he₁]
  exact ⟨hB₀,hB₁⟩

end KAM.III
