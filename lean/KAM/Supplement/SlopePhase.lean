import KAM.Supplement.SlopeOsc
import KAM.I.NewtonReal
import KAM.II.LagRows

/-! Normalization of a finite slope, in radians. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip MeasureTheory Real
open KAM.III.Profile Filter Topology
open scoped ComplexConjugate


def normalizeSlope (R : ℝ) (u : KAM.I.Strip.Seq) : KAM.I.Strip.Seq := ((R:ℂ)⁻¹) • u

lemma normalized_sparse {m L : ℕ} {u : KAM.I.Strip.Seq} {R : ℝ} (hR : 0 < R)
    (hr : RealSeq u) (hz : u 0 = 0)
    (hd : ∀ i : ℤ, L < i.natAbs → u i = 0)
    (hs : ∃ S : Finset ℕ, S.card ≤ m ∧ ∀ q : ℕ, 0 < q → u (q:ℤ) ≠ 0 → q ∈ S)
    (hb : R / 2 ≤ ∑' i : ℤ, ‖u i‖) (hu : ∑' i : ℤ, ‖u i‖ ≤ R) :
    SparseSlope m L (normalizeSlope R u) := by
  have hnorm : (∑' i : ℤ, ‖normalizeSlope R u i‖) = R⁻¹ * ∑' i : ℤ, ‖u i‖ := by
    simp only [normalizeSlope, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR, tsum_mul_left]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [normalizeSlope, Pi.smul_apply, smul_eq_mul, hr i, map_mul, map_inv₀,
      Complex.conj_ofReal]
  · simp [normalizeSlope, hz]
  · intro i hi
    simp [normalizeSlope, hd i hi]
  · obtain ⟨S,hS,he⟩ := hs
    refine ⟨(S.image (fun q : ℕ => (q:ℤ))) ∪ S.image (fun q : ℕ => -(q:ℤ)), ?_, ?_⟩
    · refine (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le
        Finset.card_image_le).trans ?_)
      omega
    · intro i hi
      have hi' : u i ≠ 0 := by intro e; exact hi (by simp [normalizeSlope,e])
      have h0 : i ≠ 0 := by rintro rfl; exact hi' hz
      have hn : u (i.natAbs : ℤ) ≠ 0 := by
        rcases le_total 0 i with h|h
        · rwa [show (i.natAbs : ℤ) = i by omega]
        rw [show (i.natAbs : ℤ) = -i by omega, hr, ← norm_pos_iff, Complex.norm_conj]
        exact norm_pos_iff.mpr hi'
      have hq := he i.natAbs (by omega) hn
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_total 0 i with h|h
      · exact Or.inl ⟨_,hq,by omega⟩
      · exact Or.inr ⟨_,hq,by omega⟩
  · rw [hnorm, le_inv_mul_iff₀ hR]
    linarith
  · rw [hnorm, inv_mul_le_iff₀ hR, mul_one]
    exact hu

theorem normalize_eval {R : ℝ} (hR : 0 < R) (u : KAM.I.Strip.Seq) (x : ℝ) :
    (R:ℂ) * eval (normalizeSlope R u) x = eval u x := by
  rw [normalizeSlope, eval_scale, mul_inv_cancel_left₀ (by exact_mod_cast hR.ne')]

lemma phaseRate_eq (p : Phase) : (∑' i : ℤ, ‖D p.seq i‖) = 2 * π * phaseRate p := by
  simp only [D, KAM.I.Coeff.diagonal_apply, norm_mul, norm_mode, mul_assoc, phaseRate, tsum_mul_left]

lemma phase_normal {p : Phase} {m L : ℕ} (hs : sparse m p) (hd : degree L p)
    (hr : 0 < phaseRate p) :
    SparseSlope m L (normalizeSlope (2 * π * phaseRate p) (D p.seq)) := by
  apply normalized_sparse (by positivity) p.real.differentiated
  · simp [D, KAM.I.Coeff.diagonal_apply, p.mean_zero]
  · intro i hi
    simp [D, KAM.I.Coeff.diagonal_apply, hd i hi]
  · obtain ⟨S,hs,hS⟩ := hs
    refine ⟨S,hs,fun q hq he => hS q hq ?_⟩
    intro e
    exact he (by simp [D, KAM.I.Coeff.diagonal_apply, e])
  · rw [phaseRate_eq]
    exact half_le_self (by positivity)
  · rw [phaseRate_eq]

theorem phase_osc_error {p : Phase} {m L : ℕ} (hs : sparse m p) (hd : degree L p)
    (hr : 0 < phaseRate p) (b : ℤ) {τ η : ℝ} (ht : 0 < τ) (hη : 0 < η) (hu : η < 1) :
    ‖unitCoeff (phaseExp p) b‖ ≤ oscError m L (2 * π * phaseRate p) 0 τ η := by
  let R := 2 * π * phaseRate p
  have hR : 0 < R := by unfold R; positivity
  have hp := phase_normal hs hd hr
  have hd' : Mem 0 (D p.seq) := by
    have hh := (hp.mem.scale (R : ℂ)).1
    rw [normalizeSlope, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hR.ne'), one_smul] at hh
    exact hh
  let F (x : ℝ) := phaseExp p x * wave (-b) x
  let H (x : ℝ) := eval (D p.seq) x * Complex.I + mode (-b)
  have he (x : ℝ) : phaseExp p x = Complex.exp (eval p.seq x * Complex.I) := by
    rw [phaseExp, Phase.val, p.real.eval_real]
  have hF (x : ℝ) : HasDerivAt F (F x * H x) x := by
    have he' : HasDerivAt (phaseExp p) (phaseExp p x * (eval (D p.seq) x * Complex.I)) x := by
      rw [funext he]
      exact ((KAM.I.Shell.deriv_at_axis p.stripMem hd' x).mul_const _).cexp
    rw [show F x * H x = phaseExp p x * (eval (D p.seq) x * Complex.I) * wave (-b) x +
      phaseExp p x * (mode (-b) * wave (-b) x) by unfold F H; ring]
    exact he'.mul (KAM.II.wave_deriv_lag (-b) (x:ℂ)).comp_ofReal
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)
  refine hp.oscillation (2 * π * (b:ℝ) / R) hF
    (hc.mul (((hd'.continuous_eval le_rfl).mul continuous_const).add continuous_const))
    ?_ ?_ hR ht hη hu ?_
  · have h1 := KAM.II.wave_period_lag (-b) 0
    have h2 := p.periodic 0
    rw [zero_add] at h1 h2
    simp only [F, phaseExp, h2, Complex.ofReal_one, Complex.ofReal_zero, h1]
  · intro x
    unfold F
    rw [norm_mul,phaseExp_norm,wave_real,mul_one]
  · intro x
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero]
    unfold H
    rw [← normalize_eval hR (D p.seq) x]
    change _ = Complex.I * (R:ℂ) * (eval (normalizeSlope R (D p.seq)) x - _) * F x
    rw [mode]
    push_cast
    have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp
    ring

end KAM.Supplement
