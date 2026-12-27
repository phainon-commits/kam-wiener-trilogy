import KAM.Supplement.ShiftRamp

/-! Uniform real jet bounds and quantitative logarithmic approximation. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Packet KAM.III KAM.III.Profile
open Finset MeasureTheory Set Filter
open scoped ComplexConjugate Topology ContDiff

theorem shiftRamp_jet_size {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n (m : ℕ), m ≤ 24 → size 0 (fourierJet m (shiftRamp ε n)) ≤ B := by
  obtain ⟨C,hC,hSaw⟩ := smoothSaw_jet_budget 26
  let A := C*ε⁻¹^26
  let B := (2*Real.pi)^24*A
  refine ⟨max 1 (B*forceSeriesMass),le_max_left _ _,?_⟩
  intro n m hm
  let f := fourierJet m (shiftRamp ε n)
  have hRow (k : ℤ) : Strip.mass 0 f k ≤ B*(1/|(k:ℝ)|^2) := by
    by_cases hk : k=0
    · simp [hk,f,fourierJet,Coeff.diagonal_apply,shiftRamp_zero hε,Strip.mass]
    have hk₁ : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hk₀ := zero_lt_one.trans_le hk₁
    have hMode : 1 ≤ ‖mode k‖ := by
      rw [norm_mode]
      exact one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) hk₁
    have hjets := real_smooth_coeff_jet_bound (smoothSaw_smooth hε ⊤) (smoothSaw_periodic ε)
      26 (hSaw ε hε hε' 26 le_rfl) k
    change |(k:ℝ)|^26*‖unitCoeff (fun x => (smoothSaw ε x:ℂ)) k‖ ≤ A at hjets
    have hK : ‖(shiftKernelWeight n k:ℂ)‖≤1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (shiftKernelWeight_right n k).1]
      exact (shiftKernelWeight_right n k).2
    have hPow : ‖mode k‖^m ≤ ‖mode k‖^24 := pow_le_pow_right₀ hMode hm
    have ha : |(k:ℝ)|^24*‖unitCoeff (fun x => (smoothSaw ε x:ℂ)) k‖ ≤ A/|(k:ℝ)|^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hk₀)).mpr
      nlinarith only [hjets]
    unfold f B
    simp only [Strip.mass,weight_real,one_mul,fourierJet,Coeff.diagonal_apply,norm_mul,norm_pow,shiftRamp]
    calc
      _ ≤ ‖mode k‖^24*‖unitCoeff (fun x => (smoothSaw ε x:ℂ)) k‖ := by
        apply mul_le_mul hPow _ (by positivity) (by positivity)
        exact mul_le_of_le_one_left (norm_nonneg _) hK
      _ ≤ (2*Real.pi)^24*A*(1/|(k:ℝ)|^2) := by
        rw [norm_mode,mul_pow,mul_assoc]
        exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by ring)
  have hs := (forceSeriesMass_summable.mul_left B).of_nonneg_of_le (Strip.mass_nonneg _ _) hRow
  exact ((hs.tsum_le_tsum hRow (forceSeriesMass_summable.mul_left B)).trans_eq
    (by unfold forceSeriesMass; rw [tsum_mul_left])).trans (le_max_right _ _)

theorem shiftRamp_cauchy {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ,
      ContDiff ℝ ∞ (value (shiftRamp ε n)) ∧
      (∀ m ≤ (24:ℕ), ∀ x : ℝ, |iteratedDeriv m (value (shiftRamp ε n)) x| ≤ B) ∧
      ∀ ρ : ℝ, 0 ≤ ρ →
        size ρ (shiftRamp ε n) ≤ B*Real.exp (2*Real.pi*ρ*n) ∧
        size ρ (D (shiftRamp ε n)) ≤ B*Real.exp (2*Real.pi*ρ*n) := by
  obtain ⟨B,hB,hCost⟩ := shiftRamp_jet_size hε hε'
  refine ⟨B,hB,fun n => ?_⟩
  have hMem := shiftRamp_mem ε n 1
  have hSm : ContDiff ℝ ∞ (value (shiftRamp ε n)) := contDiff_infty.mpr (fun m =>
    evalJet_smooth (by norm_num : (0:ℝ)<1) hMem m)
  have hJetMem (m : ℕ) (ρ : ℝ) : Mem ρ (fourierJet m (shiftRamp ε n)) :=
    shift_finite_mem (n:=n) (fun j hj => by
      simp [fourierJet,Coeff.diagonal_apply,shiftRamp_support ε hj]) ρ
  have hBound (m : ℕ) (hm : m ≤ 24) (ρ : ℝ) (hρ : 0 ≤ ρ) :
      size ρ (fourierJet m (shiftRamp ε n)) ≤ B*Real.exp (2*Real.pi*ρ*n) := by
    let f := fourierJet m (shiftRamp ε n)
    have hh := (hJetMem m 0).bound (g:=f) (σ:=ρ) (C:=Real.exp (2*Real.pi*ρ*n)) (fun j => by
      by_cases hj : j.natAbs≤n
      · unfold Strip.mass
        rw [weight_real,one_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold Strip.weight
        have hJ : |(j:ℝ)| ≤ (n:ℝ) := by rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]; exact_mod_cast hj
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hJ (by positivity))
      · simp [Strip.mass,f,fourierJet,Coeff.diagonal_apply,shiftRamp_support ε (not_le.mp hj)])
    exact (hh.2.trans (mul_le_mul_of_nonneg_left (hCost n m hm) (Real.exp_pos _).le)).trans_eq (mul_comm _ _)
  refine ⟨hSm,fun m hm x => ?_,fun ρ hρ => ?_⟩
  · unfold value
    rw [iteratedDeriv_evalJet (by norm_num : (0:ℝ)<1) hMem m]
    unfold evalJet
    exact ((Complex.abs_re_le_norm _).trans ((hJetMem m 0).eval_bound (by simp))).trans (hCost n m hm)
  · refine ⟨by simpa only [fourierJet_zero] using hBound 0 (by decide) ρ hρ,?_⟩
    have hd := fourierJet_succ 0 (shiftRamp ε n)
    rw [fourierJet_zero] at hd
    rw [← hd]
    exact hBound 1 (by decide) ρ hρ

theorem shiftRamp_concentration {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {P : ℝ}, 1 ≤ P → ∀ x : ℝ,
      Int.fract x ∈ Icc (2*ε) (1-2*ε) →
      |value (shiftRamp ε ⌈c*Real.log P⌉₊) x-(Int.fract x-1/2)| ≤ K*P^(-4:ℝ) := by
  let a := -(Real.log (Real.cos (Real.pi*ε)^2))
  have hE : Real.pi*ε ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by nlinarith only [mul_pos Real.pi_pos hε,Real.pi_pos],
      by nlinarith only [mul_lt_mul_of_pos_left hε' Real.pi_pos]⟩
  have hcos₀ := Real.cos_pos_of_mem_Ioo hE
  have hcos₁ : Real.cos (Real.pi*ε)<1 := by
    rw [← Real.cos_zero]
    apply Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩
      ⟨by positivity,by linarith [hE.2,Real.pi_pos]⟩
    positivity
  have ha : 0 < a := neg_pos.mpr (Real.log_neg (sq_pos_of_pos hcos₀)
    (by nlinarith only [hcos₁, hcos₀, mul_pos (sub_pos.mpr hcos₁) (show 0 < 1+Real.cos (Real.pi*ε) by positivity)]))
  let c := 8/a
  let K := 8/a+2
  refine ⟨c,K,by positivity,by positivity,?_⟩
  intro P hP x hx
  let n := ⌈c*Real.log P⌉₊
  have hp : 0 < P := zero_lt_one.trans_le hP
  have h₁ : -a*(n:ℝ)/2 ≤ (-4:ℝ)*Real.log P := by
    have hh := mul_le_mul_of_nonneg_left (Nat.le_ceil (c*Real.log P)) ha.le
    have he : a*(c*Real.log P)=8*Real.log P := by unfold c; field_simp
    rw [he] at hh
    linarith only [hh]
  have h₂ : Real.exp (-a*(n:ℝ)/2) ≤ P^(-4:ℝ) := by
    rw [Real.rpow_def_of_pos hp,mul_comm (Real.log P)]
    exact Real.exp_le_exp.mpr h₁
  have h₃ : (Real.cos (Real.pi*ε))^(2*n)=Real.exp (-a*(n:ℝ)/2)*Real.exp (-a*(n:ℝ)/2) := by
    rw [← Real.exp_add,show -a*(n:ℝ)/2+ -a*(n:ℝ)/2= -a*(n:ℝ) by ring]
    unfold a
    rw [neg_neg,mul_comm (Real.log _) (n:ℝ),Real.exp_nat_mul,Real.exp_log (sq_pos_of_pos hcos₀),pow_mul]
  have h₄ : 2*(2*n+1:ℝ)*Real.exp (-a*(n:ℝ)/2) ≤ K := by
    rw [show -a*(n:ℝ)/2=-(a*(n:ℝ)/2) by ring,Real.exp_neg,← div_eq_mul_inv]
    rw [div_le_iff₀ (Real.exp_pos _)]
    have hl := Real.add_one_le_exp (a*(n:ℝ)/2)
    have hK : 0 ≤ K := by unfold K; positivity
    refine (show _ ≤ K*(a*(n:ℝ)/2+1) from ?_).trans (mul_le_mul_of_nonneg_left hl hK)
    have he : (8/a)*a=8 := div_mul_cancel₀ _ ha.ne'
    unfold K
    nlinarith only [he,(show 0≤8/a by positivity),mul_nonneg ha.le (Nat.cast_nonneg n)]
  exact (shiftRamp_affine hε hx n).trans (by
    rw [h₃,← mul_assoc]
    exact mul_le_mul h₄ h₂ (Real.exp_pos _).le (by positivity))

end KAM.Supplement
