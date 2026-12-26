import KAM.III.ProfileEnergy
import Mathlib.Algebra.Field.GeomSum

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.III.Profile MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

theorem parseval_pair_unit {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioc (0:ℝ) 1))) :
    HasSum (fun i : ℤ => unitCoeff f i*conj (unitCoeff g i))
      (∫ x in (0:ℝ)..1, f x*conj (g x)) := by
  let : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  have hf₀ : MemLp f 2 (volume.restrict (Ioc (0:ℝ) (0+1))) := by simpa only [zero_add] using hf
  have hg₀ : MemLp g 2 (volume.restrict (Ioc (0:ℝ) (0+1))) := by simpa only [zero_add] using hg
  let F := hf₀.memLp_liftIoc.haarAddCircle
  let G := hg₀.memLp_liftIoc.haarAddCircle
  let fl := F.toLp
  let gl := G.toLp
  have hh := lp.hasSum_inner (𝕜 := ℂ) (fourierBasis.repr gl) (fourierBasis.repr fl)
  rw [LinearIsometryEquiv.inner_map_map,MeasureTheory.L2.inner_def] at hh
  have hcf (n : ℤ) : fourierBasis.repr fl n = unitCoeff f n := by
    rw [fourierBasis_repr,fourierCoeff_congr_ae F.coeFn_toLp,fourierCoeff_liftIoc_eq]
    simpa only [zero_add] using (coeff_as_Fourier f n).symm
  have hcg (n : ℤ) : fourierBasis.repr gl n = unitCoeff g n := by
    rw [fourierBasis_repr,fourierCoeff_congr_ae G.coeFn_toLp,fourierCoeff_liftIoc_eq]
    simpa only [zero_add] using (coeff_as_Fourier g n).symm
  simp only [hcf,hcg,RCLike.inner_apply'] at hh
  have he : (∫ t, conj (gl t)*fl t ∂AddCircle.haarAddCircle) =
      ∫ x in (0:ℝ)..1, f x*conj (g x) := by
    calc
      _ = ∫ t : AddCircle 1, conj (AddCircle.liftIoc 1 0 g t)*AddCircle.liftIoc 1 0 f t
          ∂AddCircle.haarAddCircle := by
        apply integral_congr_ae
        filter_upwards [F.coeFn_toLp,G.coeFn_toLp] with t ht hs
        rw [show fl t=AddCircle.liftIoc 1 0 f t from ht,show gl t=AddCircle.liftIoc 1 0 g t from hs]
      _ = ∫ t : AddCircle 1, AddCircle.liftIoc 1 0 (fun x => f x*conj (g x)) t
          ∂AddCircle.haarAddCircle := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        change conj (AddCircle.liftIoc 1 0 g t)*AddCircle.liftIoc 1 0 f t = _
        rw [mul_comm]
        rfl
      _ = _ := by
        rw [AddCircle.integral_haarAddCircle,AddCircle.integral_liftIoc_eq_intervalIntegral]
        simp
  rw [he] at hh
  simpa only [mul_comm] using hh

theorem coeff_shift_periodic {f : ℝ → ℂ} (hf : Function.Periodic f 1) (c : ℝ) (k : ℤ) :
    unitCoeff (fun x => f (x+c)) k = wave k c*unitCoeff f k := by
  let g := fun x : ℝ => f x*wave (-k) x
  have hg : Function.Periodic g 1 := by
    intro x
    unfold g
    rw [hf x,Complex.ofReal_add,Complex.ofReal_one,wave_translate,wave_one,mul_one]
  have he : (∫ x in (0:ℝ)..1, g (x+c)) = ∫ x in (0:ℝ)..1,g x := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ),hg.intervalIntegral_add_eq c 0,zero_add]
  have hw : wave k c*wave (-k) c = 1 := by rw [← wave_add,add_neg_cancel]; simp [wave,mode]
  have hh (x : ℝ) : f (x+c)*wave (-k) x = wave k c*g (x+c) := by
    unfold g
    rw [Complex.ofReal_add,wave_translate]
    linear_combination -(f (x+c)*wave (-k) x)*hw
  unfold unitCoeff
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul,he]

theorem wave_one_div_iff {P : ℕ} (hP : 0 < P) (k : ℤ) :
    wave k ((1:ℝ)/P:ℝ) = 1 ↔ (P:ℤ) ∣ k := by
  have hp : (0:ℝ) < P := Nat.cast_pos.mpr hP
  rw [wave,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,hn⟩
    have he := congrArg Complex.im hn
    simp only [mode,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im] at he
    norm_num at he
    have hh : (k:ℝ) = (P:ℝ)*n := by
      rw [show (2*Real.pi*(k:ℝ))*(P:ℝ)⁻¹ = (2*Real.pi)*((k:ℝ)/P) by ring] at he
      have hx : (2*Real.pi)*((k:ℝ)/P) = (2*Real.pi)*(n:ℝ) := he.trans (by ring)
      have hπ : (2*Real.pi:ℝ) ≠ 0 := by positivity
      exact ((div_eq_iff hp.ne').mp (mul_left_cancel₀ hπ hx)).trans (mul_comm _ _)
    exact ⟨n,by exact_mod_cast hh⟩
  · rintro ⟨n,rfl⟩
    refine ⟨n,?_⟩
    have hPc : (P:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    unfold mode
    push_cast
    field_simp

theorem sum_wave_grid {P : ℕ} (hP : 0 < P) (k : ℤ) :
    (∑ j ∈ Finset.range P, wave k ((j:ℝ)/P:ℝ)) = if (P:ℤ) ∣ k then (P:ℂ) else 0 := by
  let z := wave k ((1:ℝ)/P:ℝ)
  have h (j : ℕ) : wave k ((j:ℝ)/P:ℝ) = z^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_div,Complex.ofReal_add,wave_translate,ih,pow_succ]
  simp_rw [h]
  by_cases hD : (P:ℤ) ∣ k
  · rw [if_pos hD,show z=1 from (wave_one_div_iff hP k).2 hD]
    simp
  · rw [if_neg hD,geom_sum_eq (show z≠1 from fun e => hD ((wave_one_div_iff hP k).1 e)),← h]
    rw [div_self (Nat.cast_ne_zero.mpr hP.ne'),Complex.ofReal_one,wave_one,sub_self,zero_div]

def gridAverage (P : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (P:ℂ)⁻¹ * ∑ j ∈ Finset.range P, f (x+(j:ℝ)/P)

theorem gridAverage_continuous (P : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (gridAverage P f) := by
  apply continuous_const.mul
  exact continuous_finsetSum _ fun j _ => hf.comp (continuous_id.add continuous_const)

theorem coeff_gridAverage_of_integrable {P : ℕ} (hP : 0 < P) {f : ℝ → ℂ}
    (hf : Function.Periodic f 1) (k : ℤ)
    (hI : ∀ j : ℕ, IntervalIntegrable
      (fun x : ℝ => f (x+(j:ℝ)/P) * wave (-k) x) volume 0 1) :
    unitCoeff (gridAverage P f) k = if (P:ℤ) ∣ k then unitCoeff f k else 0 := by
  have hPC : (P:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  unfold unitCoeff at *
  simp only [gridAverage,mul_assoc,Finset.sum_mul]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j _ => hI j)]
  change (P:ℂ)⁻¹ * (∑ j ∈ Finset.range P,
    unitCoeff (fun x => f (x+(j:ℝ)/P)) k) = _
  simp_rw [coeff_shift_periodic hf]
  rw [← Finset.sum_mul,sum_wave_grid hP]
  split_ifs with h
  · rw [← mul_assoc,inv_mul_cancel₀ hPC,one_mul]
    rfl
  · simp

theorem coeff_gridAverage {P : ℕ} (hP : 0 < P) {f : ℝ → ℂ}
    (hC : Continuous f) (hf : Function.Periodic f 1) (k : ℤ) :
    unitCoeff (gridAverage P f) k = if (P:ℤ) ∣ k then unitCoeff f k else 0 := by
  apply coeff_gridAverage_of_integrable hP hf k
  intro j
  exact ((hC.comp (continuous_id.add continuous_const)).mul
    (wave_continuous _)).intervalIntegrable 0 1

theorem periodic_grid_correlation {P : ℕ} (hP : 0 < P) {f g : ℝ → ℂ}
    (hC : Continuous f) (hf : Function.Periodic f 1)
    (hg : MemLp g 2 (volume.restrict (Ioc (0:ℝ) 1))) :
    HasSum (fun i : ℤ => if (P:ℤ) ∣ i then unitCoeff f i * conj (unitCoeff g i) else 0)
      ((P:ℂ)⁻¹ * ∑ j ∈ Finset.range P, ∫ x in (0:ℝ)..1, f (x+(j:ℝ)/P)*conj (g x)) := by
  have hMem {u : ℝ → ℂ} (hu : Continuous u) :
      MemLp u 2 (volume.restrict (Ioc (0:ℝ) 1)) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
    refine (memLp_const C).mono' hu.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Ioc_subset_Icc_self hx)
  have hInt (j : ℕ) : IntervalIntegrable (fun x => f (x+(j:ℝ)/P)*conj (g x)) volume 0 1 := by
    have hf' : MemLp (fun x : ℝ => f (x+(j:ℝ)/P)) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
      hMem (hC.comp (continuous_id.add continuous_const))
    have hg' : MemLp (fun x => conj (g x)) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
      hg.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hg.1)
        (Filter.Eventually.of_forall fun x => (Complex.norm_conj (g x)).symm)
    have hh := hf'.integrable_mul hg'
    rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
    exact hh
  convert parseval_pair_unit (hMem (gridAverage_continuous P hC)) hg using 1
  · funext i
    rw [coeff_gridAverage hP hC hf]
    split_ifs <;> simp
  · simp only [gridAverage,mul_assoc,Finset.sum_mul]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j _ => hInt j)]

theorem gridAverage_periodic {P : ℕ} (hP : 0 < P) {f : ℝ → ℂ}
    (hf : Function.Periodic f 1) : Function.Periodic (gridAverage P f) (1/(P:ℝ)) := by
  intro x
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  unfold gridAverage
  congr 1
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  have he (j : ℕ) : x+1/((p+1:ℕ):ℝ)+(j:ℝ)/((p+1:ℕ):ℝ)=
      x+((j+1:ℕ):ℝ)/((p+1:ℕ):ℝ) := by
    rw [Nat.cast_succ j,add_div]
    ring
  have hp' : ((p+1:ℕ):ℝ) ≠ 0 := by positivity
  simp_rw [he]
  rw [div_self hp',hf]
  simp

theorem gridAverage_bound {P : ℕ} (hP : 0 < P) {f : ℝ → ℂ} {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) (x : ℝ) : ‖gridAverage P f x‖ ≤ B := by
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  rw [gridAverage,norm_mul,norm_inv,norm_natCast]
  calc
    _ ≤ (P:ℝ)⁻¹ * ∑ j ∈ Finset.range P, ‖f (x+(j:ℝ)/P)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hp.le)
    _ ≤ (P:ℝ)⁻¹ * ((P:ℝ)*B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.range P)
        (fun j _ => hf (x+(j:ℝ)/P))
    _ = B := inv_mul_cancel_left₀ hp.ne' _

theorem periodic_bounded_grid_correlation {P : ℕ} (hP : 0 < P) {f g : ℝ → ℂ} {B : ℝ}
    (hm : Measurable f) (hf : Function.Periodic f 1) (hB : ∀ x, ‖f x‖ ≤ B)
    (hg : MemLp g 2 (volume.restrict (Ioc (0:ℝ) 1))) :
    HasSum (fun i : ℤ => if (P:ℤ) ∣ i then unitCoeff f i * conj (unitCoeff g i) else 0)
      ((P:ℂ)⁻¹ * ∑ j ∈ Finset.range P, ∫ x in (0:ℝ)..1, f (x+(j:ℝ)/P)*conj (g x)) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hmem (p : ENNReal) {u : ℝ → ℂ} (hu : Measurable u) (h : ∀ x, ‖u x‖ ≤ B) :
      MemLp u p μ :=
    (memLp_const B).mono' hu.aestronglyMeasurable (Filter.Eventually.of_forall h)
  have hmg (j : ℕ) : Measurable (fun x : ℝ => f (x+(j:ℝ)/P)) :=
    hm.comp (measurable_id.add measurable_const)
  have hma : Measurable (gridAverage P f) := by
    apply measurable_const.mul
    exact Finset.measurable_sum _ (fun j _ => hmg j)
  have hInt (j : ℕ) : IntervalIntegrable (fun x => f (x+(j:ℝ)/P)*conj (g x)) volume 0 1 := by
    have hc : MemLp (fun x => conj (g x)) 2 μ :=
      hg.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hg.1)
        (Filter.Eventually.of_forall fun x => (Complex.norm_conj (g x)).symm)
    rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
    exact (hmem 2 (hmg j) (fun x => hB _)).integrable_mul hc
  have hco (k : ℤ) (j : ℕ) :
      IntervalIntegrable (fun x : ℝ => f (x+(j:ℝ)/P)*wave (-k) x) volume 0 1 := by
    rw [intervalIntegrable_iff,uIoc_of_le zero_le_one]
    apply memLp_one_iff_integrable.mp
    exact hmem 1 ((hmg j).mul (wave_continuous _).measurable) (fun x => by
      rw [norm_mul,wave_real, mul_one]
      exact hB _)
  convert parseval_pair_unit (hmem 2 hma (gridAverage_bound hP hB)) hg using 1
  · funext i
    rw [coeff_gridAverage_of_integrable hP hf i (hco i)]
    split_ifs <;> simp
  · simp only [gridAverage,mul_assoc,Finset.sum_mul]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j _ => hInt j)]

end KAM.III.History
