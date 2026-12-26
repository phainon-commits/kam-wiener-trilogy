import KAM.III.VariationPhysical

/-! The elementary exponent and counting conversions for the slow-grid
variation bound. -/
noncomputable section
namespace KAM.III
open Finset

def cutoffExponent (β μ : ℝ) : ℝ := (β+0.5-μ)/2.01

theorem cutoffExponent_balance {P β μ : ℝ} (hP : 0 < P) :
    (P^cutoffExponent β μ)^(3-r) = P^(-β)*P^(μ-0.5) := by
  rw [← Real.rpow_mul hP.le,← Real.rpow_add hP]
  congr 1
  unfold cutoffExponent r
  ring

theorem cutoffExponent_balance_deriv {P β μ : ℝ} (hP : 0 < P) :
    (P^cutoffExponent β μ)^(4-r) = P^(-β)*P^(μ-0.5)*P^cutoffExponent β μ := by
  have hr : 0 < P^cutoffExponent β μ := Real.rpow_pos_of_pos hP _
  rw [← cutoffExponent_balance hP]
  have he := Real.rpow_add hr (3-r) 1
  rw [Real.rpow_one,show 3-r+1=4-r by ring] at he
  exact he

theorem ceil_blocks {a b width : ℝ} (hab : a ≤ b) (hw : 0 < width) :
    let n := ⌈(b-a)/width⌉₊
    b-a ≤ (n:ℝ)*width ∧ (n:ℝ) ≤ 1+(b-a)/width := by
  dsimp only
  exact ⟨(div_le_iff₀ hw).mp (Nat.le_ceil _),
    (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hab) hw.le)).le.trans_eq (by ring)⟩

theorem exists_logarithmic_degree {P M B : ℝ}
    (hP : 1 ≤ P) (hM : 1 ≤ M) (hB : 0 ≤ B) :
    ∃ n : ℕ, (1/2:ℝ)^n*(M*P^B) ≤ 1 ∧
      (n:ℝ) ≤ 1+(Real.log M+B*Real.log P)/Real.log 2 := by
  let a := (Real.log M+B*Real.log P)/Real.log 2
  have ha : 0 ≤ a := div_nonneg
    (add_nonneg (Real.log_nonneg hM) (mul_nonneg hB (Real.log_nonneg hP)))
    (Real.log_nonneg (by norm_num))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let n := ⌈a⌉₊
  have hn : a ≤ n := Nat.le_ceil _
  have hh := (div_le_iff₀ h2).mp hn
  have hP' : 0 < P := zero_lt_one.trans_le hP
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have he : M*P^B ≤ (2:ℝ)^n := by
    have ht := Real.exp_le_exp.mpr hh
    rw [Real.exp_add,Real.exp_log hM',mul_comm B,← Real.rpow_def_of_pos hP',
      mul_comm (n:ℝ) (Real.log 2),
      ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),Real.rpow_natCast] at ht
    exact ht
  refine ⟨n,?_,(Nat.ceil_lt_add_one ha).le.trans_eq (by dsimp [a]; ring)⟩
  have hm : (0:ℝ) < (2:ℝ)^n := by positivity
  rw [one_div,inv_pow,mul_comm,← div_eq_mul_inv,div_le_iff₀ hm,one_mul]
  exact he

theorem partitionVariation_mul {f g : ℝ → ℝ} {n : ℕ} {u : ℕ → ℝ} {M N : ℝ}
    (hf : ∀ i, |f (u i)| ≤ M) (hg : ∀ i, |g (u i)| ≤ N) :
    partitionVariation (fun x => f x*g x) n u ≤
      N*partitionVariation f n u+M*partitionVariation g n u := by
  unfold partitionVariation
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  rw [show f (u (i+1))*g (u (i+1))-f (u i)*g (u i) =
    (f (u (i+1))-f (u i))*g (u (i+1))+f (u i)*(g (u (i+1))-g (u i)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,mul_comm N]
  exact add_le_add (mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _))


theorem paper_degree_budget {P β μ d δ c cMax B₀ B : ℝ}
    (hP : 1 ≤ P) (hβ : β ≤ 2) (hμ : 0 ≤ μ) (hd : 0 < d)
    (hδ : d*P^(μ-0.5) ≤ δ) (hc : 0 < c) (hcM : c ≤ cMax)
    (hB₀ : 0 ≤ B₀) (hB : |B| ≤ B₀*P) :
    let M := max 1 (256*cMax*(2/d+B₀))
    ∃ n : ℕ, (1/2:ℝ)^n*(2*δ⁻¹+|B|) ≤ P^(-β)/(256*c) ∧
      (n:ℝ) ≤ 1+(Real.log M+3*Real.log P)/Real.log 2 := by
  let M := max 1 (256*cMax*(2/d+B₀))
  have hP' := zero_lt_one.trans_le hP
  have hδ' : 0 < δ := (mul_pos hd (Real.rpow_pos_of_pos hP' _)).trans_le hδ
  have hδi := inv_anti₀ (mul_pos hd (Real.rpow_pos_of_pos hP' (μ-0.5))) hδ
  rw [mul_inv,← Real.rpow_neg hP'.le] at hδi
  have hδi' : δ⁻¹ ≤ d⁻¹*P := hδi.trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hP (show -(μ-0.5) ≤ 1 by linarith))) (by positivity))
  have hS : 2*δ⁻¹+|B| ≤ (2/d+B₀)*P := by
    rw [div_eq_inv_mul]
    nlinarith [add_le_add (mul_le_mul_of_nonneg_left hδi' (by norm_num : (0:ℝ) ≤ 2)) hB]
  have hMp : 1 ≤ M := le_max_left _ _
  obtain ⟨n,hn,hn'⟩ := exists_logarithmic_degree hP hMp (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨n,?_,hn'⟩
  have hM' : 256*c*(2/d+B₀) ≤ M :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcM (by norm_num))
      (by positivity)).trans (le_max_right _ _)
  have he : P^β * P ≤ P^(3:ℝ) := by
    have h := Real.rpow_add hP' β 1
    rw [Real.rpow_one] at h
    rw [← h]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  have hS' : 256*c*(2*δ⁻¹+|B|)*P^β ≤ M*P^(3:ℝ) := by
    calc
      _ ≤ 256*c*((2/d+B₀)*P)*P^β := by gcongr
      _ = (256*c*(2/d+B₀))*(P^β*P) := by ring
      _ ≤ _ := mul_le_mul hM' he (by positivity) (zero_le_one.trans hMp)
  have hb := (mul_le_mul_of_nonneg_left hS' (show (0:ℝ) ≤ (1/2:ℝ)^n by positivity)).trans hn
  have he' : 0 < P^β := Real.rpow_pos_of_pos hP' _
  rw [Real.rpow_neg hP'.le]
  apply (le_div_iff₀ (show 0 < 256*c by positivity)).2
  rw [← one_div (P^β)]
  apply (le_div_iff₀ he').2
  exact (le_of_eq (by rw [one_div]; ring)).trans hb

theorem paper_tail_budget {P β μ d δ c A R : ℝ}
    (hP : 0 < P) (hR : R = P^cutoffExponent β μ) (hd : 0 < d)
    (hδ : d*P^(μ-0.5) ≤ δ) (hc : 0 < c) (hsmall : 4*A*c ≤ d) :
    2*(A*R^(3-r))/δ ≤ P^(-β)/(2*c) ∧
    2*(A*R^(4-r))/δ ≤ P^(-β)*R/(2*c) := by
  have hd' : 0 < d*P^(μ-0.5) := mul_pos hd (Real.rpow_pos_of_pos hP _)
  have hδ' := hd'.trans_le hδ
  have hR' : 0 < R := hR.symm ▸ Real.rpow_pos_of_pos hP _
  have h₁ : R^(3-r) = P^(-β)*P^(μ-0.5) := by rw [hR,cutoffExponent_balance hP]
  have h₂ : R^(4-r) = R^(3-r)*R := by rw [h₁,hR,cutoffExponent_balance_deriv hP]
  have hbase : 2*(A*R^(3-r))/δ ≤ P^(-β)/(2*c) := by
    rw [h₁]
    apply (div_le_div_iff₀ hδ' (show 0 < 2*c by positivity)).2
    have hD : 4*A*c*P^(μ-0.5) ≤ δ :=
      (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hP.le _)).trans hδ
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hP.le _))
  refine ⟨hbase,?_⟩
  rw [h₂]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hbase hR'.le).trans_eq (by ring))

end KAM.III



