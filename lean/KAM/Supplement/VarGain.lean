import KAM.Supplement.VarTaylor
import KAM.Supplement.VarBounds
import KAM.III.ProfileEnergy

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile MeasureTheory
open scoped ContDiff

theorem varWave_smooth (m : ℤ) : ContDiff ℝ ∞ (fun x : ℝ => wave m x) := by
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem varCarrier_smooth {p : Phase} {d : ℕ} (hp : degree d p) (b : ℤ) :
    ContDiff ℝ ∞ (varCarrier b p) := by
  let S := Finset.Icc (-(d:ℤ)) (d:ℤ)
  have hS (j : ℤ) (hj : j ∉ S) : p.seq j = 0 := by
    apply hp
    by_contra! he
    apply hj
    change j ∈ Finset.Icc (-(d:ℤ)) (d:ℤ)
    rw [Finset.mem_Icc,← abs_le,Int.abs_eq_natAbs]
    exact_mod_cast he
  have he (x : ℝ) : eval p.seq x = poly S p.seq x := by
    unfold eval poly
    exact tsum_eq_sum (fun j hj => by rw [hS j hj,zero_mul])
  have hp' : ContDiff ℝ ∞ p.val := by
    unfold Phase.val
    simp_rw [he]
    unfold poly
    have hf : ContDiff ℝ ∞ (fun x : ℝ => ∑ j ∈ S, p.seq j * wave j x) :=
      ContDiff.sum (fun j _ => contDiff_const.mul (varWave_smooth j))
    exact Complex.reCLM.contDiff.comp hf
  exact (varWave_smooth b).mul (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp hp').mul contDiff_const))

theorem varCarrier_periodic (p : Phase) (b : ℤ) : Function.Periodic (varCarrier b p) 1 := by
  intro x
  simp only [varCarrier,phaseExp,Complex.ofReal_add,Complex.ofReal_one,
    KAM.II.wave_period_lag,p.periodic x]

theorem varCarrier_decay {p : Phase} {d : ℕ} (hp : degree d p) (b : ℤ) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ, |(k:ℝ)|^n * ‖unitCoeff (varCarrier b p) k‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := KAM.I.Smooth.decay (varCarrier_smooth hp b) (varCarrier_periodic p b) n
  refine ⟨M,hM,fun k => ?_⟩
  simpa only [KAM.I.Smooth.coeff,unitCoeff,mul_comm (wave (-k) _)] using h k

theorem varGain_weight (x : ℝ) (hx : 1 ≤ x) (j : ℤ) (hj : (j:ℝ) = 1+x) :
    1/(4*x^2) ≤ w j := by
  have hG := golden_bounds
  have hp : 0 < (j:ℝ) - golden := by rw [hj]; linarith [hG.2]
  have hb : (j:ℝ) - golden ≤ 2*x := by rw [hj]; linarith [hG.1]
  have hpow := pow_le_pow_left₀ hp.le hb 2
  rw [show (2*x)^2 = 4*x^2 by ring] at hpow
  rw [one_div,w]
  exact inv_anti₀ (sq_pos_of_pos hp) hpow

theorem varGain_decay_rows {p : Phase} (b : ℤ) {M x : ℝ} {m : ℕ}
    (hx : 1 ≤ x) (hem : (m:ℝ)=x) (hM : 16*M ≤ x)
    (hdecay : ∀ j : ℤ, |(j:ℝ)|^4 * ‖unitCoeff (varCarrier b p) j‖ ≤ M) :
    ‖unitCoeff (varCarrier b p) (1+(m:ℤ))‖ ≤ (x^3)⁻¹/16 ∧
    ‖unitCoeff (varCarrier b p) (1+2*(m:ℤ))‖ ≤ 1/16 := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hu (j : ℤ) (hj : x ≤ (j:ℝ)) :
      ‖unitCoeff (varCarrier b p) j‖ ≤ (x^3)⁻¹/16 := by
    have hd := hdecay j
    rw [abs_of_nonneg (hp.le.trans hj)] at hd
    have ht := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hj 4)
      (norm_nonneg _)).trans hd
    have ht' : ‖unitCoeff (varCarrier b p) j‖ * x^4 ≤ x/16 := by
      rw [mul_comm] at ht
      linarith
    have he : ((x^3)⁻¹/16)*x^4=x/16 := by field_simp
    apply (mul_le_mul_iff_right₀ (pow_pos hp 4)).mp
    rw [mul_comm (x^4) ‖unitCoeff (varCarrier b p) j‖, mul_comm (x^4) ((x^3)⁻¹/16), he]
    exact ht'
  have h₁ := hu (1+(m:ℤ)) (by push_cast; rw [hem]; linarith)
  have h₂ := hu (1+2*(m:ℤ)) (by push_cast; rw [hem]; linarith)
  have hinv : (x^3)⁻¹ ≤ 1 := by
    simpa only [one_pow,inv_one] using inv_anti₀ (show 0 < (1:ℝ) from one_pos)
      (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hx 3)
  exact ⟨h₁,h₂.trans (by linarith)⟩


theorem varFinite_improve {p : Phase} {d : ℕ} (hp : degree d p) (b : ℤ) (hW : W ≤ B b p)
    (bound : ℕ) :
    ∃ (m : ℕ) (hm : (m:ℤ) ≠ 0) (t : ℝ), bound < m ∧
      (B b p < B b (varPerturb p m hm t) ∨ B b p < B b (varPerturb p m hm (-t))) := by
  obtain ⟨M,hM,hdecay⟩ := varCarrier_decay hp b 4
  obtain ⟨m,hm⟩ := exists_nat_gt (max ((bound:ℝ)+1) (max (16*M) (32*KAM.III.Profile.mass)))
  let x : ℝ := m
  let t : ℝ := (x^3)⁻¹
  let j : ℤ := 1+(m:ℤ)
  have hb₁ : (bound:ℝ)+1 < x := (le_max_left _ _).trans_lt hm
  have hMx : 16*M < x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm
  have hmass : 32*KAM.III.Profile.mass < x := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hm
  have hx : 1 ≤ x := by have h := Nat.cast_nonneg (α:=ℝ) bound; linarith
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have htp : 0 < t := inv_pos.mpr (pow_pos hxp 3)
  have hmi : (m:ℤ) ≠ 0 := by
    intro hz
    have hz' : x = 0 := by dsimp [x]; exact_mod_cast hz
    linarith
  have hbm : bound < m := by
    exact_mod_cast (show (bound:ℝ)<(m:ℝ) by dsimp [x] at hb₁; linarith)
  have hc : ‖unitCoeff (varCarrier b p) 1‖ > 1/2 := by
    have he : varCarrier b p = fun x => phaseExp p x * wave b x :=
      funext fun x => mul_comm _ _
    rw [he,varCoeff_wave]
    exact leading_coefficient p b hW
  obtain ⟨hOld,hRef⟩ := varGain_decay_rows b hx (rfl : (m:ℝ)=x) hMx.le hdecay
  change ‖unitCoeff (varCarrier b p) j‖ ≤ t/16 at hOld
  have hArg : 1/4 ≤ ‖unitCoeff (varCarrier b p) 1 +
      unitCoeff (varCarrier b p) (1+2*(m:ℤ))‖ := by
    let c := unitCoeff (varCarrier b p) 1
    let d := unitCoeff (varCarrier b p) (1+2*(m:ℤ))
    have h := norm_sub_le (c+d) d
    rw [add_sub_cancel_right] at h
    dsimp [c,d] at h
    linarith
  have hCorr : t/8 ≤ ‖varPerturbCoeff b p m t j‖ := by
    unfold varPerturbCoeff
    have hj₁ : j-(m:ℤ)=1 := by simp [j]
    have hj₂ : j+(m:ℤ)=1+2*(m:ℤ) := by unfold j; ring
    rw [hj₁,hj₂,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hArg (show 0 ≤ t/2 by positivity)]
  have hw := varGain_weight x hx j (by simp [j,x])
  have hgap : t/16 ≤ ‖varPerturbCoeff b p m t j‖ - ‖unitCoeff (varCarrier b p) j‖ := by
    linarith
  have hProd : t/(64*x^2) ≤ w j *
      (‖varPerturbCoeff b p m t j‖ - ‖unitCoeff (varCarrier b p) j‖) := by
    calc
      t/(64*x^2) = (1/(4*x^2))*(t/16) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul hw hgap (by positivity) (weight_nonneg j)
  have hsmall : KAM.III.Profile.mass*(t^2/2) < t/(64*x^2) := by
    have h₆ : 0 < 64*x^6 := by positivity
    apply (mul_lt_mul_iff_right₀ h₆).mp
    have hleft : KAM.III.Profile.mass*(t^2/2)*(64*x^6)=32*KAM.III.Profile.mass := by
      dsimp [t]
      field_simp; ring
    have hright : t/(64*x^2)*(64*x^6)=x := by
      dsimp [t]
      field_simp
    rw [mul_comm (64*x^6) (KAM.III.Profile.mass*(t^2/2)), mul_comm (64*x^6) (t/(64*x^2)), hleft, hright]
    exact hmass
  have H := varPerturb_average p b (m:ℤ) hmi t j
  refine ⟨m,hmi,t,hbm,?_⟩
  by_contra hn
  push Not at hn
  linarith

theorem varPerturb_sparse {s : ℕ} {p : Phase} (hp : sparse s p) (m : ℕ)
    (hm : (m:ℤ) ≠ 0) (t : ℝ) : sparse (s+1) (varPerturb p m hm t) := by
  obtain ⟨S,hS,hmem⟩ := hp
  classical
  refine ⟨insert m S, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS), ?_⟩
  intro j hj hj'
  by_cases he : j=m
  · simp [he]
  have hji : (j:ℤ) ≠ (m:ℤ) := by exact_mod_cast he
  have hjn : (j:ℤ) ≠ -(m:ℤ) := by omega
  have hpj : p.seq (j:ℤ) ≠ 0 := by
    simpa [varPerturb,varAddPhase,varCosPhase,spike,hji,hjn] using hj'
  exact Finset.mem_insert_of_mem (hmem _ hj hpj)

theorem sparse_score_improve {s : ℕ} {p : Phase} (hp : sparse s p) (b : ℤ) (hW : W ≤ B b p) :
    ∃ q : Phase, sparse (s+1) q ∧ B b p < B b q := by
  obtain ⟨d,hd⟩ := sparse_has_degree hp
  obtain ⟨m,hm,t,_,h⟩ := varFinite_improve hd b hW d
  rcases h with h|h
  · exact ⟨_,varPerturb_sparse hp m hm t,h⟩
  · exact ⟨_,varPerturb_sparse hp m hm (-t),h⟩

end KAM.Supplement
