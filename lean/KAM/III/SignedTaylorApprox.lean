import KAM.III.SignedChordRotation
import KAM.III.VariationGrid

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set Polynomial

def rotatedChordSeries (u : Strip.Seq) (δ θ : ℝ) : Strip.Seq :=
  translate θ (chordSeries u δ 0)-chordSeries u δ 0

theorem rotatedChordSeries_spec {ω ρ : ℝ} {F u : Strip.Seq}
    (h : Solution ω ρ F u) (hρ : 0 < ρ) (hu : RealSeq u) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    Mem ρ (rotatedChordSeries u δ θ) ∧ size ρ (rotatedChordSeries u δ θ) ≤ 4/δ ∧
      ∀ x : ℝ, (eval (rotatedChordSeries u δ θ) x).re = signedDifference θ (chordLog u δ) x ∧
        (eval (D (rotatedChordSeries u δ θ)) x).re = signedDifference θ (chordCurvature u δ) x := by
  let f := chordSeries u δ 0
  let g := rotatedChordSeries u δ θ
  obtain ⟨hf,hf',hfval⟩ := chordSeries_spec hρ.le h.deriv h.small hu δ 0
  obtain ⟨ht,ht'⟩ := hf.translate_bound θ
  obtain ⟨hg,hg'⟩ := ht.sub hf
  have hb : size ρ g ≤ 4/δ := by
    have hh := add_le_add hf' hf'
    rw [abs_of_pos hδ,abs_zero,add_zero] at hh
    rw [ht'] at hg'
    exact (hg'.trans hh).trans_eq (by ring)
  have hval (x : ℝ) : (eval g x).re = signedDifference θ (chordLog u δ) x := by
    have hx : |((x:ℝ):ℂ).im| ≤ ρ := by simpa using hρ.le
    unfold g rotatedChordSeries
    rw [ht.eval_sub hf hx,eval_translate,← Complex.ofReal_add,hfval,hfval]
    simp only [Complex.sub_re,Complex.ofReal_re,sub_zero,signedDifference]
  refine ⟨hg,hb,fun x => ⟨hval x,?_⟩⟩
  have hD := (hg.hasDeriv (z := (x:ℂ)) (by simpa using hρ)).comp_ofReal
  have hDr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hD
  have hr : HasDerivAt (signedDifference θ (chordLog u δ))
      (signedDifference θ (chordCurvature u δ) x) x := by
    have H := (((chordLog_hasDeriv h hρ δ (x+θ)).comp x ((hasDerivAt_id x).add_const θ))).sub
      (chordLog_hasDeriv h hρ δ x)
    change HasDerivAt (signedDifference θ (chordLog u δ))
      (chordCurvature u δ (x+θ)*1-chordCurvature u δ x) x at H
    simpa only [mul_one,signedDifference] using H
  change HasDerivAt (fun y : ℝ => (eval g y).re) (eval (D g) x).re x at hDr
  rw [funext hval] at hDr
  exact hDr.unique hr

theorem signed_chord_taylor {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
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
    (degree : ℕ) (x₀ : ℝ) :
    let ρ := (1/32:ℝ)/N
    let U := axisPrefix ω f H
    let E (s K : ℝ) := |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^s+
      K*|θ-((ℓ:ℝ)*ω-k)|
    ∃ T : ℝ[X], T.natDegree ≤ degree ∧
      ∀ x, |x-x₀| ≤ ρ/4 →
        |signedDifference θ (chordLog U δ) x-T.eval x| ≤ E (3-r) K₀+(1/2:ℝ)^degree*(4/δ) ∧
        |signedDifference θ (chordCurvature U δ) x-T.derivative.eval x| ≤
          E (4-r) K₁+(4/ρ)*(1/2:ℝ)^degree*(4/δ) := by
  let V := axisPrefix ω f N
  let ρ := (1/32:ℝ)/N
  let g := rotatedChordSeries V δ θ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hv := (finite_prefix reg hw le_rfl hN₀ ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (le_refl N) f)).1
  obtain ⟨hm,hs,hv⟩ := rotatedChordSeries_spec hv hρ (Jet.unpack_real _ _).2 hδ θ
  refine ⟨localTaylor g x₀ (degree+1),localTaylor_degree _ _ _,?_⟩
  intro x hx
  obtain ⟨h₀,h₁⟩ := signed_chord_rotation h reg j hR hN hN₀ hH hNH hf hsmall hδ ℓ k hK₀ hK₁ x
  obtain ⟨ht,ht'⟩ := localTaylor_C1 hm hρ hx degree
  rw [(hv x).1] at ht
  rw [(hv x).2] at ht'
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add h₀ (ht.trans (mul_le_mul_of_nonneg_left hs (by positivity)))),
    (abs_sub_le _ _ _).trans (add_le_add h₁ (ht'.trans (mul_le_mul_of_nonneg_left hs (by positivity))))⟩

end KAM.III
