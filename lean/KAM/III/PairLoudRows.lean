import KAM.III.PairLoudFastPhase

/-! The multipliers selected by the common phase have positive curvature and a
uniformly long interval of admissible integer rows. -/
noncomputable section
namespace KAM.III.History.LoudPhase

def phase (U L η P : ℝ) (l : ℤ) (y : ℝ) : ℝ :=
  L/(U*η)*(Real.exp (η*y)-1)-(l:ℝ)*P/U*y

def phaseD (U L η P : ℝ) (l : ℤ) (y : ℝ) : ℝ :=
  L/U*Real.exp (η*y)-(l:ℝ)*P/U

def phaseDD (U L η : ℝ) (y : ℝ) : ℝ :=
  L*η/U*Real.exp (η*y)

theorem phase_deriv {U L η P : ℝ} (hη : η ≠ 0) (l : ℤ) (y : ℝ) :
    HasDerivAt (phase U L η P l) (phaseD U L η P l y) y := by
  have hEq : L/(U*η)*(Real.exp (η*y)*(η*1))=L/U*Real.exp (η*y) := by
    rcases eq_or_ne U 0 with rfl|hU
    · simp
    · field_simp
  have h := ((((hasDerivAt_id y).const_mul η).exp.sub_const 1).const_mul (L/(U*η))).sub
    ((hasDerivAt_id y).const_mul ((l:ℝ)*P/U))
  simpa only [phase,phaseD,id_eq,Pi.sub_apply,mul_one,hEq,show L/(U*η)*(Real.exp (η*y)*η)=L/U*Real.exp (η*y) by simpa only [mul_one] using hEq] using! h

theorem phase_second (U L η P : ℝ) (l : ℤ) (y : ℝ) :
    HasDerivAt (phaseD U L η P l) (phaseDD U L η y) y := by
  have h := (((hasDerivAt_id y).const_mul η).exp.const_mul (L/U)).sub_const ((l:ℝ)*P/U)
  have he : L/U*(Real.exp (η*y)*(η*1))=L*η/U*Real.exp (η*y) := by ring
  simpa only [phaseD,phaseDD,id_eq,he] using! h

def stationaryPoint (L η P : ℝ) (l : ℤ) :=
  Real.log ((l:ℝ)*P/L)/η

theorem stationary {U L η P : ℝ} (hU : 0 < U) (hL : 0 < L) (hη : 0 < η)
    {l : ℤ} (hl : 0 < (l:ℝ)*P) :
    phaseD U L η P l (stationaryPoint L η P l)=0 := by
  have he : η*stationaryPoint L η P l=Real.log ((l:ℝ)*P/L) := by
    unfold stationaryPoint
    field_simp
  rw [phaseD,he,Real.exp_log (div_pos hl hL)]
  field_simp
  ring

def intervalRows (A B : ℝ) : Finset ℤ :=
  Finset.Icc ⌈A⌉ ⌊B⌋

theorem intervalRows_mem {A B : ℝ} {i : ℤ} :
    i ∈ intervalRows A B ↔ A ≤ (i:ℝ) ∧ (i:ℝ) ≤ B := by
  rw [intervalRows,Finset.mem_Icc,Int.ceil_le,Int.le_floor]

theorem intervalRows_card {A B : ℝ} (h : 2 ≤ B-A) :
    (B-A)/2 ≤ ((intervalRows A B).card:ℝ) := by
  have hA := Int.ceil_lt_add_one A
  have hB := Int.sub_one_lt_floor B
  have h₀ : (0:ℝ) ≤ (⌊B⌋:ℤ)+1-(⌈A⌉:ℤ) := by linarith only [hA,hB,h]
  have h₁ : (0:ℤ) ≤ (⌊B⌋:ℤ)+1-(⌈A⌉:ℤ) := by exact_mod_cast h₀
  rw [intervalRows,Int.card_Icc]
  have hcast : (((⌊B⌋:ℤ)+1-(⌈A⌉:ℤ)).toNat : ℝ) = (((⌊B⌋:ℤ)+1-(⌈A⌉:ℤ)):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h₁
  rw [hcast]
  linarith only [hA,hB,h]

theorem exp_difference {a b η : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hη : 0 < η) :
    η*(b-a) ≤ Real.exp (η*b)-Real.exp (η*a) := by
  have h₁ := Real.add_one_le_exp (η*(b-a))
  have he : 0 ≤ η*(b-a) := by positivity
  have h₂ := Real.exp_monotone (mul_nonneg hη.le ha)
  rw [Real.exp_zero] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg (η*a))
  have h₄ := mul_le_mul_of_nonneg_right h₂ he
  rw [← Real.exp_add,show η*a+η*(b-a)=η*b by ring] at h₃
  nlinarith only [h₃,h₄]

theorem stationary_rows {A B U L P η : ℝ} (hA : 0 ≤ A) (hAB : A < B)
    (hU : 0 < U) (hL : 0 < L) (hP : 0 < P) (hη : 0 < η)
    (hlarge : 2 ≤ (L/P)*η*(B-A)) :
    ∃ S : Finset ℤ, (L/P)*η*(B-A)/2 ≤ (S.card:ℝ) ∧
      ∀ l ∈ S, A ≤ stationaryPoint L η P l ∧ stationaryPoint L η P l ≤ B ∧
        phaseD U L η P l (stationaryPoint L η P l)=0 := by
  let a := (L/P)*Real.exp (η*A)
  let b := (L/P)*Real.exp (η*B)
  have hab : (L/P)*η*(B-A) ≤ b-a := by
    unfold a b
    have h := mul_le_mul_of_nonneg_left (exp_difference hA hAB.le hη) (div_nonneg hL.le hP.le)
    linarith only [show (L/P)*η*(B-A)=(L/P)*(η*(B-A)) by ring,h]
  refine ⟨intervalRows a b, (div_le_div_of_nonneg_right hab (by norm_num)).trans
      (intervalRows_card (hlarge.trans hab)),?_⟩
  intro l hl
  have hl' := intervalRows_mem.mp hl
  have hl₀ : 0 < (l:ℝ) := (mul_pos (div_pos hL hP) (Real.exp_pos _)).trans_le hl'.1
  have hlow : Real.exp (η*A) ≤ (l:ℝ)*P/L := by
    apply (le_div_iff₀ hL).2
    have ha := mul_le_mul_of_nonneg_right hl'.1 hP.le
    unfold a at ha
    have he : L/P*Real.exp (η*A)*P=Real.exp (η*A)*L := by field_simp
    rwa [he] at ha
  have hhigh : (l:ℝ)*P/L ≤ Real.exp (η*B) := by
    apply (div_le_iff₀ hL).2
    have hb := mul_le_mul_of_nonneg_right hl'.2 hP.le
    unfold b at hb
    have he : L/P*Real.exp (η*B)*P=Real.exp (η*B)*L := by field_simp
    rwa [he] at hb
  have hlow' := Real.strictMonoOn_log.monotoneOn (Real.exp_pos (η*A))
    (div_pos (mul_pos hl₀ hP) hL) hlow
  have hhigh' := Real.strictMonoOn_log.monotoneOn (div_pos (mul_pos hl₀ hP) hL)
    (Real.exp_pos (η*B)) hhigh
  rw [Real.log_exp] at hlow' hhigh'
  exact ⟨(le_div_iff₀ hη).2 (by simpa only [mul_comm] using hlow'),
    (div_le_iff₀ hη).2 (by simpa only [mul_comm] using hhigh'),
    stationary hU hL hη (mul_pos hl₀ hP)⟩

end KAM.III.History.LoudPhase
