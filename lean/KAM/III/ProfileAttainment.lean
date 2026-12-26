import KAM.III.ProfileCompact

/-! Attainment of the penalized finite-budget variational problem. -/
noncomputable section
namespace KAM.III.Profile
open Set

def limitShift (T : ℝ) : ℤ := ⌈T/Real.pi⌉
def shifts (T : ℝ) : Finset ℤ := Finset.Icc (1-limitShift T) (1+limitShift T)
def cap (T : ℝ) := T/(2*Real.pi)

def declaredObjective (T : ℝ) (b : ℤ) (x : InBudget (cap T)) : ℝ :=
  penalty T (boxCost x.val) * B b (budgetPhase x)

theorem declared_continuous (T : ℝ) (b : ℤ) : Continuous (declaredObjective T b) := by
  have hc : Continuous (fun x : InBudget (cap T) => boxCost x.val) :=
    continuous_boxCost.comp continuous_subtype_val
  have hp : Continuous (fun x : InBudget (cap T) => penalty T (boxCost x.val)) := by
    unfold penalty
    exact (continuous_const.sub ((continuous_const.mul hc).div_const T)).max continuous_const
  exact hp.mul (continuous_budgetScore b)

theorem declared_le_actual {T : ℝ} (hT : 0 < T) (b : ℤ) (x : InBudget (cap T)) :
    declaredObjective T b x ≤ objective T b (budgetPhase x) := by
  unfold declaredObjective objective penalty
  apply mul_le_mul_of_nonneg_right _ (B_nonneg _ _)
  apply max_le_max _ le_rfl
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (budgetPhase_cost x) (show 0 ≤ 2*Real.pi by positivity)) hT.le
  linarith

theorem feasible_cap {T : ℝ} (hT : 0 < T) (b : ℤ) (p : Phase)
    (hobj : W ≤ objective T b p) : p.cost ≤ cap T := by
  have hW : 0 < W := (by norm_num : 0 < (6.85:ℝ)).trans_le peak_lower
  by_contra h
  have hn : cap T < p.cost := lt_of_not_ge h
  have hp : 1 < 2*Real.pi*p.cost/T := by
    apply (lt_div_iff₀ hT).2
    have hd := (div_lt_iff₀ (show 0 < 2*Real.pi by positivity)).1 hn
    linarith
  have hpen : penalty T p.cost = 0 := max_eq_right (by linarith)
  rw [objective,hpen,zero_mul] at hobj
  exact (not_lt_of_ge hobj) hW

theorem feasible_shift {T : ℝ} (hT : 0 < T) (b : ℤ) (p : Phase)
    (hobj : W ≤ objective T b p) : b ∈ shifts T := by
  have ht : 0 ≤ T/Real.pi := div_nonneg hT.le Real.pi_pos.le
  have hl := Int.le_ceil (T/Real.pi)
  have hl₀ : 0 ≤ limitShift T := by
    exact_mod_cast (show (0:ℝ) ≤ (limitShift T:ℝ) from ht.trans hl)
  have hB : W ≤ B b p := hobj.trans (objective_mass' hT)
  have hcp := feasible_cap hT b p hobj
  have hv := shift_restriction p b hB
  unfold shifts
  rw [Finset.mem_Icc]
  rcases hv with h|h
  · subst b
    omega
  · have hi : |(b:ℝ)-1| ≤ (limitShift T:ℝ) := by
      refine h.le.trans ((mul_le_mul_of_nonneg_left hcp (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
      unfold cap
      calc
        _ = T/Real.pi := by ring
        _ ≤ _ := hl
    have hi' : |b-1| ≤ limitShift T := by exact_mod_cast hi
    exact ⟨by linarith [(abs_le.mp hi').1], by linarith [(abs_le.mp hi').2]⟩
where
  objective_mass' {T : ℝ} {p : Phase} {b : ℤ} (ht : 0 < T) : objective T b p ≤ B b p :=
    ((mul_le_mul_of_nonneg_right (penalty_le_one ht p.cost_nonneg) (B_nonneg _ _)).trans_eq (one_mul _))

theorem profile_attained {T : ℝ} (hT : 0 < T) :
    ∃ b : ℤ, ∃ p : Phase, b ∈ shifts T ∧ p.cost ≤ cap T ∧ C T = objective T b p := by
  let images := ⋃ b ∈ shifts T, Set.range (declaredObjective T b)
  have hcomp : IsCompact images := (shifts T).isCompact_biUnion
    (fun b _ => isCompact_range (declared_continuous T b))
  have hw : W ∈ images := by
    have hzero : objective T 1 Phase.zero = W := by simp [objective,penalty,B_zero,Phase.zero_cost,W]
    have hz := feasible_cap hT 1 Phase.zero hzero.ge
    have hs := feasible_shift hT 1 Phase.zero hzero.ge
    refine mem_iUnion₂.mpr ⟨1,hs,⟨embedBudget Phase.zero hz,?_⟩⟩
    rw [declaredObjective,embedded_cost,embedded_phase]
    exact hzero
  obtain ⟨M,hM,hmax⟩ := hcomp.exists_isMaxOn ⟨W,hw⟩ continuous_id.continuousOn
  obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hM
  obtain ⟨x,hbx⟩ := hx
  have hCM : C T ≤ M := by
    rw [C,if_neg hT.ne']
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨⟨j,p⟩,rfl⟩
    by_cases h : W ≤ objective T j p
    · have hp := feasible_cap hT j p h
      have hs := feasible_shift hT j p h
      apply hmax
      refine mem_iUnion₂.mpr ⟨j,hs,⟨embedBudget p hp,?_⟩⟩
      rw [declaredObjective,embedded_cost,embedded_phase]
    · exact (le_of_lt (lt_of_not_ge h)).trans (hmax hw)
  have hMp : M ≤ objective T b (budgetPhase x) := hbx ▸ declared_le_actual hT b x
  refine ⟨b,budgetPhase x,hb,?_ ,le_antisymm (hCM.trans hMp) (objective_le hT b _)⟩
  exact (budgetPhase_cost x).trans x.val.1.property.2

end KAM.III.Profile
