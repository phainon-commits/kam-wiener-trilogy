import KAM.Supplement.BandOscPartition
import KAM.Supplement.BandTrigRoots
import KAM.Supplement.SlopeLog

/-! High-amplitude suppression for a finite-degree phase in the
presence of an arbitrary quadratic drift. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Set Real
open scoped ComplexConjugate

theorem band_level_roots {d : ℕ} {u : Seq} (hu : Mem 0 u) (hr : RealSeq u)
    (h₀ : u 0=0) (hN : ∀ i : ℤ, d < i.natAbs → u i=0) {z : ℝ} (hz : z≠0) :
    ∃ T : Finset ℝ, T.card≤2*d ∧
      ∀ x ∈ Ioo (0:ℝ) 1, (eval u (x:ℂ)).re=z → x∈T := by
  let v := u-spike 0 (z:ℂ)
  have hmem := (hu.sub (mem_spike 0 0 (z:ℂ))).1
  have hv : bandCut d v=v := by
    funext i
    by_cases hi : i.natAbs≤d
    · exact if_pos hi
    · have hne : i≠0 := by rintro rfl; simp at hi
      simp only [bandCut,if_neg hi,v,Pi.sub_apply,spike,if_neg hne,
        hN i (lt_of_not_ge hi),sub_zero]
  have he (x : ℝ) : eval v x=eval u x-(z:ℂ) := by
    rw [show v=u-spike 0 (z:ℂ) from rfl,hu.eval_sub (mem_spike _ _ _) (by simp),
      eval_spike,wave_zero_mode,mul_one]
  rcases bandTrigRoots d v with h|⟨T,hT,hroot⟩
  · simp only [hv] at h
    have hzero := hmem.fourier le_rfl (0:ℤ)
    have hEq : (∫ x in (0:ℝ)..1, eval v x*conj (wave 0 x))=0 := by
      simp_rw [h,zero_mul,intervalIntegral.integral_zero]
    change _=v 0 at hzero
    rw [hEq] at hzero
    have ht : (0:ℂ)=-(z:ℂ) := by simpa [v,spike,h₀] using hzero
    exact False.elim (hz (by exact_mod_cast (neg_eq_zero.mp ht.symm)))
  · refine ⟨T,hT,fun x hx hx' => hroot x hx ?_⟩
    rw [hv,he,← hr.eval_real x,hx',sub_self]

theorem band_osc_finite {d : ℕ} {u : Seq} (hu : SparseSlope d d u) {η Λ μ : ℝ}
    (hη : 0 < η) (hη₁ : η<1) (hΛ : 0 < Λ) (hμ : 0 < μ)
    {φ p p₁ p₂ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (p x) x)
    (hp : ∀ x, HasDerivAt p (p₁ x) x) (hp₁ : ∀ x, HasDerivAt p₁ (p₂ x) x)
    (hPos : ∀ x ∈ Icc (0:ℝ) 1, η ≤ (eval u (x:ℂ)).re → Λ ≤ p₂ x)
    (hNeg : ∀ x ∈ Icc (0:ℝ) 1, (eval u (x:ℂ)).re≤ -η → p₂ x≤ -Λ) :
    ‖∫ x in (0:ℝ)..1, waveR (φ x)‖ ≤
      (4*(d:ℝ)+1)*(2*(π+(2+π)/‖mode 1‖)/μ + 2*μ^2/Λ)+logLoss d η := by
  obtain ⟨Tp,hTp,hTpos⟩ := band_level_roots hu.mem hu.real hu.zero hu.cutoff hη.ne'
  obtain ⟨Tn,hTn,hTneg⟩ := band_level_roots hu.mem hu.real hu.zero hu.cutoff (neg_ne_zero.mpr hη.ne')
  let g (x : ℝ) := (eval u (x:ℂ)).re
  let F (x : ℝ) := waveR (φ x)
  let E := 2*(π+(2+π)/‖mode 1‖)/μ + 2*μ^2/Λ
  have hE : 0≤E := by dsimp [E]; positivity
  have hg : Continuous g := Complex.continuous_re.comp (hu.mem.continuous_eval le_rfl)
  have hF : Continuous F := (wave_continuous 1).comp
    (continuous_iff_continuousAt.mpr (fun x => (hφ x).continuousAt))
  have h := band_osc_partition zero_le_one hη hE hg hF (fun x => (waveR_norm _).le)
    (Tp∪Tn) (fun x hx h => h.elim (fun hp => Finset.mem_union_left _ (hTpos x hx hp))
      (fun hn => Finset.mem_union_right _ (hTneg x hx hn)))
    (fun x y hx hxy hy hsign => band_third_phase hxy hΛ hμ hφ hp hp₁
      (hsign.elim (fun h => Or.inl (fun s hs => hPos s ⟨hx.trans hs.1,hs.2.trans hy⟩ (h s hs)))
        (fun h => Or.inr (fun s hs => hNeg s ⟨hx.trans hs.1,hs.2.trans hy⟩ (h s hs)))))
  have hCut : ((Tp∪Tn).card:ℝ)+1 ≤ 4*(d:ℝ)+1 := by
    exact_mod_cast (show (Tp∪Tn).card+1≤4*d+1 by
      have hh := Finset.card_union_le Tp Tn
      omega)
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right hCut hE) ?_)
  have hEq (x : ℝ) : |g x| = ‖eval u (x:ℂ) - (0:ℂ)‖ := by
    rw [sub_zero,← hu.real.eval_real x,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [hEq]
  let U := {x : ℝ | ‖eval u (x:ℂ)-(0:ℂ)‖≤η}
  have hm : MeasurableSet U := (isClosed_le
    ((hu.mem.continuous_eval le_rfl).sub continuous_const).norm continuous_const).measurableSet
  have hBound := hu.sublevel 0 hη hη₁
  change (volume.restrict (Ioc (0:ℝ) 1)).real U ≤ logLoss d η at hBound
  rw [← integral_indicator_one hm,← intervalIntegral.integral_of_le zero_le_one] at hBound
  change (∫ x in (0:ℝ)..1, U.indicator (fun _ => (1:ℝ)) x)≤logLoss d η
  exact hBound

end KAM.Supplement
