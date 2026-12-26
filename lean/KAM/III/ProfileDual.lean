import KAM.III.ProfileBudget

/-! Duality between the phase coefficients and the unit ball. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set
open scoped ComplexConjugate

def dualVal (u : ℤ → ℂ) : ℝ :=
  ∫ x in (0:ℝ)..1, ‖eval u x‖

def polar (z : ℂ) : ℂ := if z = 0 then 1 else z/(‖z‖:ℂ)

theorem polar_norm (z : ℂ) : ‖polar z‖ = 1 := by
  unfold polar
  split
  · simp
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr ‹_›)]

theorem mul_polar_conj (z : ℂ) : z*conj (polar z) = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [polar,if_neg hz,map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [show (‖z‖:ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hz]

theorem polar_mul_conj (z : ℂ) : polar z*conj z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [polar,if_neg hz,div_mul_eq_mul_div,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [show (‖z‖:ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hz]

theorem dual_mem {u : ℤ → ℂ} (hu : ∀ j, ‖u j‖ ≤ w j) : Mem 0 u := by
  have h := weight_summable.of_nonneg_of_le (fun j => norm_nonneg (u j)) hu
  change Summable (fun j => KAM.I.Strip.weight 0 j*‖u j‖)
  simpa [KAM.I.Strip.weight] using h

theorem wave_conjugate (j : ℤ) (x : ℝ) : conj (wave j x) = wave (-j) x := by
  simp only [wave, ← Complex.exp_conj, map_mul, mode, Complex.conj_ofReal,
    Complex.conj_I, Int.cast_neg, mul_neg, Complex.ofReal_neg, neg_mul]

theorem pair_tsum {u : ℤ → ℂ} {f : ℝ → ℂ} (hu : ∀ j, ‖u j‖ ≤ w j)
    (hf : Measurable f) (hsize : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    HasSum (fun j => conj (u j)*unitCoeff f j)
      (∫ x in (0:ℝ)..1, f x * conj (eval u x)) := by
  let G := fun (j : ℤ) (x : ℝ) => conj (u j)*(f x*wave (-j) x)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a:=(0:ℝ)) (b:=1) (μ:=volume) (F:=G)
    (fun j _ => w j) (fun j => (measurable_const.mul (hf.mul (wave_continuous (-j)).measurable)).aestronglyMeasurable)
    (fun j => hsize.mono fun x hx _ => by
      dsimp only [G]
      rw [norm_mul,norm_mul,Complex.norm_conj,wave_real,mul_one]
      exact (mul_le_mul (hu j) hx (norm_nonneg _) (weight_nonneg _)).trans_eq (mul_one _))
    (Filter.Eventually.of_forall fun _ _ => weight_summable) intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ => by
      have hs := ((dual_mem hu).terms (z:=x) (by simp : |(x:ℂ).im| ≤ 0)).of_norm.hasSum
      have hc : HasSum (fun j => conj (u j*wave j x)) (conj (eval u x)) :=
        (RCLike.hasSum_conj' ℂ).mpr hs
      have hG (j : ℤ) : G j x = f x * conj (u j*wave j x) := by
        unfold G
        rw [map_mul,wave_conjugate]
        ring
      simp_rw [hG]
      exact hc.mul_left _)
  simpa only [G,intervalIntegral.integral_const_mul,unitCoeff] using h

theorem dual_le_K {u : ℤ → ℂ} (hu : ∀ j, ‖u j‖ ≤ w j) : dualVal u ≤ K := by
  let f : ℝ → ℂ := fun x => polar (eval u x)
  have hc := (dual_mem hu).continuous_eval le_rfl
  have hf : Measurable f := (measurable_const.piecewise (hc.measurable (measurableSet_singleton (0:ℂ)))
    (hc.measurable.div (Complex.continuous_ofReal.comp hc.norm).measurable))
  have hfsize : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => (polar_norm _).le
  have hp := (pair_tsum hu hf hfsize).tsum_eq
  simp_rw [f,polar_mul_conj] at hp
  have hpi : ∫ x in (0:ℝ)..1, (‖eval u x‖:ℂ) = (dualVal u:ℂ) := by
    exact Complex.ofRealCLM.intervalIntegral_comp_comm (hc.norm.intervalIntegrable _ _)
  rw [hpi] at hp
  have hd (j : ℤ) : ‖conj (u j)*unitCoeff f j‖ ≤ w j*‖unitCoeff f j‖ := by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hu j) (norm_nonneg _)
  have hs : Summable (fun j => w j*‖unitCoeff f j‖) := by
    have he (j : ℤ) : w j*‖unitCoeff f j‖ ≤ w j := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (coeff_bound_ae hfsize j) (weight_nonneg j)
    exact weight_summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)) he
  have ht := hs.of_nonneg_of_le (fun j => norm_nonneg _) hd
  have hd' : dualVal u ≤ weightedScore f := by
    calc
      _ = ‖(dualVal u:ℂ)‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
        exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
      _ = ‖∑' j, conj (u j)*unitCoeff f j‖ := by rw [hp]
      _ ≤ _ := (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hd hs)
  exact hd'.trans (le_csSup weightedScore_bdd ⟨f,⟨hf,hfsize⟩,rfl⟩)

theorem aligned_dual {f : ℝ → ℂ} (hf : Measurable f) (hsize : ∀ᵐ x ∂volume, ‖f x‖ ≤ 1) :
    ∃ u : ℤ → ℂ, (∀ j, ‖u j‖ = w j) ∧ weightedScore f ≤ dualVal u := by
  let u := fun j => (w j:ℂ)*polar (unitCoeff f j)
  have hU (j : ℤ) : ‖u j‖ = w j := by
    dsimp only [u]
    rw [norm_mul,polar_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg _)]
  refine ⟨u,hU,?_⟩
  have he (j : ℤ) :
      conj (u j)*unitCoeff f j = ((w j*‖unitCoeff f j‖:ℝ):ℂ) := by
    dsimp only [u]
    rw [map_mul,Complex.conj_ofReal,mul_assoc,mul_comm (conj (polar _)),mul_polar_conj,
      Complex.ofReal_mul]
  have hp := (pair_tsum (fun j => (hU j).le) hf hsize).tsum_eq
  simp_rw [he,← Complex.ofReal_tsum] at hp
  change ((weightedScore f:ℝ):ℂ) = _ at hp
  have hC := (dual_mem (fun j => (hU j).le)).continuous_eval le_rfl
  calc
    _ ≤ ‖((weightedScore f:ℝ):ℂ)‖ := by simp [Complex.norm_real,Real.norm_eq_abs,le_abs_self]
    _ = _ := hp ▸ rfl
    _ ≤ ∫ x in (0:ℝ)..1, ‖f x*conj (eval u x)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ dualVal u := by
      have hfn : IntervalIntegrable (fun x => ‖f x*conj (eval u x)‖) volume 0 1 := by
        let : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) 1)) :=
          isFiniteMeasure_restrict.mpr (by rw [uIoc_of_le zero_le_one]; exact measure_Ioc_lt_top.ne)
        have hmem : MemLp (fun x => f x*conj (eval u x)) 1 (volume.restrict (uIoc 0 1)) := by
          apply MemLp.of_bound (hf.mul hC.star.measurable).aestronglyMeasurable mass
          apply (ae_restrict_of_ae hsize).mono
          intro x hx
          change ‖f x*conj (eval u x)‖ ≤ mass
          rw [norm_mul,Complex.norm_conj]
          refine (mul_le_of_le_one_left (norm_nonneg _) hx).trans ?_
          exact ((dual_mem (fun j => (hU j).le)).eval_bound (z:=x) (by simp)).trans
            (by simp [KAM.I.Strip.size,KAM.I.Strip.mass,KAM.I.Strip.weight,hU,mass])
        exact intervalIntegrable_iff.mpr (memLp_one_iff_integrable.mp hmem).norm
      apply intervalIntegral.integral_mono_ae zero_le_one hfn (hC.norm.intervalIntegrable _ _)
      exact hsize.mono fun x hx => by
        change ‖f x*conj (eval u x)‖ ≤ ‖eval u x‖
        rw [norm_mul,Complex.norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg _) hx

theorem duality : K = sSup (dualVal '' {u : ℤ → ℂ | ∀ j, ‖u j‖ = w j}) := by
  have hb : BddAbove (dualVal '' {u : ℤ → ℂ | ∀ j, ‖u j‖ = w j}) := by
    exact ⟨K, by rintro _ ⟨u, hu, rfl⟩; exact dual_le_K (fun j => (hu j).le)⟩
  apply le_antisymm
  · unfold K
    have hn : (weightedScore '' {f : ℝ → ℂ | Measurable f ∧ ∀ᵐ x ∂volume, ‖f x‖ ≤ 1}).Nonempty :=
      ⟨weightedScore (fun _ => 0), ⟨_,⟨measurable_const,
      Filter.Eventually.of_forall (by simp)⟩,rfl⟩⟩
    apply csSup_le hn
    rintro _ ⟨f,⟨hm,hs⟩,rfl⟩
    obtain ⟨u,hu,hu'⟩ := aligned_dual hm hs
    exact hu'.trans (le_csSup hb ⟨u,hu,rfl⟩)
  · have hn : (dualVal '' {u : ℤ → ℂ | ∀ j, ‖u j‖ = w j}).Nonempty :=
      ⟨dualVal (fun j => (w j:ℂ)), ⟨_,fun j => by
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg j)],rfl⟩⟩
    apply csSup_le hn
    rintro _ ⟨u,hu,rfl⟩
    exact dual_le_K (fun j => (hu j).le)

end KAM.III.Profile
