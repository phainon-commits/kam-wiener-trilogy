import KAM.III.ProfileDerivative

/-! Compact budget balls using a separate variable for the declared cost. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set
open scoped ComplexConjugate

abbrev CoeffBox (Z : ℝ) := ℤ → Metric.closedBall (0:ℂ) Z
abbrev BudgetBox (Z : ℝ) := Icc (0:ℝ) Z × CoeffBox Z

def boxSeq {Z : ℝ} (x : BudgetBox Z) (j : ℤ) : ℂ := x.2 j
def boxCost {Z : ℝ} (x : BudgetBox Z) : ℝ := x.1
def partialCost {Z : ℝ} (S : Finset ℤ) (x : BudgetBox Z) :=
  ∑ j ∈ S, KAM.I.Wiener.weight s j*‖boxSeq x j‖

def budgetBall (Z : ℝ) : Set (BudgetBox Z) :=
  {x | RealSeq (boxSeq x) ∧ boxSeq x 0 = 0 ∧ ∀ S, partialCost S x ≤ boxCost x}

abbrev InBudget (Z : ℝ) := budgetBall Z

instance (Z : ℝ) : CompactSpace (Metric.closedBall (0:ℂ) Z) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

instance (Z : ℝ) : CompactSpace (Icc (0:ℝ) Z) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

theorem continuous_boxSeq {Z : ℝ} (j : ℤ) :
    Continuous (fun x : BudgetBox Z => boxSeq x j) :=
  (continuous_subtype_val.comp (continuous_apply j : Continuous (fun x : CoeffBox Z => x j))).comp
    continuous_snd

theorem continuous_boxCost {Z : ℝ} : Continuous (boxCost (Z:=Z)) :=
  continuous_subtype_val.comp continuous_fst

theorem continuous_partialCost {Z : ℝ} (S : Finset ℤ) :
    Continuous (partialCost (Z:=Z) S) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_boxSeq j).norm

theorem closed_budgetBall (Z : ℝ) : IsClosed (budgetBall Z) := by
  have hReal : IsClosed {x : BudgetBox Z | RealSeq (boxSeq x)} := by
    unfold RealSeq
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_eq (continuous_boxSeq (-i)) (continuous_boxSeq i).star)
  have hZero : IsClosed {x : BudgetBox Z | boxSeq x 0 = 0} :=
    isClosed_eq (continuous_boxSeq 0) continuous_const
  have hBudget : IsClosed {x : BudgetBox Z | ∀ S, partialCost S x ≤ boxCost x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun S => isClosed_le (continuous_partialCost S) continuous_boxCost)
  exact hReal.inter (hZero.inter hBudget)

instance (Z : ℝ) : CompactSpace (InBudget Z) :=
  isCompact_iff_compactSpace.mp ((closed_budgetBall Z).isCompact)

def budgetPhase {Z : ℝ} (x : InBudget Z) : Phase where
  seq := boxSeq x.val
  weighted := summable_of_sum_le
    (fun j => mul_nonneg (KAM.I.Wiener.weight_pos s j).le (norm_nonneg _)) x.property.2.2
  real := x.property.1
  mean_zero := x.property.2.1

theorem budgetPhase_cost {Z : ℝ} (x : InBudget Z) : (budgetPhase x).cost ≤ boxCost x.val :=
  (budgetPhase x).weighted.tsum_le_of_sum_le x.property.2.2

theorem budget_coordinate {Z : ℝ} (x : InBudget Z) (j : ℤ) :
    ‖boxSeq x.val j‖ ≤ Z/(KAM.I.Wiener.weight s j) := by
  apply (le_div_iff₀ (KAM.I.Wiener.weight_pos s j)).2
  have h := x.property.2.2 ({j}:Finset ℤ)
  change (∑ j ∈ ({j}:Finset ℤ), KAM.I.Wiener.weight s j*‖boxSeq x.val j‖) ≤ boxCost x.val at h
  rw [Finset.sum_singleton,mul_comm] at h
  exact h.trans x.val.1.property.2

theorem summable_inv_weight : Summable (fun j => (KAM.I.Wiener.weight s j)⁻¹) := by
  have hw := (KAM.II.Packet.weight_summable 1 zero_lt_one le_rfl).1
  refine (hw.mul_left 4).of_nonneg_of_le
    (fun j => inv_nonneg.mpr (KAM.I.Wiener.weight_pos s j).le) (fun j => ?_)
  let v := max 1 |(j:ℝ)|
  have hv : 1 ≤ v := le_max_left _ _
  have hvp := zero_lt_one.trans_le hv
  have hs : (2:ℝ) ≤ s := by norm_num [s,r]
  have h := Real.rpow_le_rpow_of_exponent_le hv hs
  rw [Real.rpow_two] at h
  have h₂ : 1+|(j:ℝ)| ≤ 2*v := by linarith [le_max_right (1:ℝ) |(j:ℝ)|]
  have hh := pow_le_pow_left₀ (show 0 ≤ 1+|(j:ℝ)| by positivity) h₂ 2
  change (v^s)⁻¹ ≤ 4 * KAM.II.Packet.weight 1 j
  refine (inv_anti₀ (sq_pos_of_pos hvp) h).trans ?_
  unfold KAM.II.Packet.weight
  rw [one_mul,mul_one_div,← one_div]
  exact (div_le_div_iff₀ (sq_pos_of_pos hvp) (by positivity)).2 (by nlinarith only [hh])

theorem continuous_budgetEval {Z : ℝ} :
    Continuous (fun q : InBudget Z × ℝ => eval (boxSeq q.1.val) q.2) := by
  unfold eval
  refine continuous_tsum (u:=fun j => Z*(KAM.I.Wiener.weight s j)⁻¹)
    (fun j => ?_) (summable_inv_weight.mul_left Z) (fun j q => ?_)
  · exact (((continuous_boxSeq j).comp continuous_subtype_val).comp continuous_fst).mul
      ((wave_continuous j).comp continuous_snd)
  · rw [norm_mul,wave_real,mul_one,← div_eq_mul_inv]
    exact budget_coordinate q.1 j

theorem continuous_budgetScore {Z : ℝ} (b : ℤ) :
    Continuous (fun x : InBudget Z => B b (budgetPhase x)) := by
  have hcont : Continuous (fun q : InBudget Z × ℝ => phaseExp (budgetPhase q.1) q.2) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp continuous_budgetEval)).mul continuous_const)
  have hcoeff (j : ℤ) :
      Continuous (fun x : InBudget Z => unitCoeff (phaseExp (budgetPhase x)) j) := by
    unfold unitCoeff
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hcont.mul ((wave_continuous (-j)).comp continuous_snd)
  unfold B
  refine continuous_tsum (u:=w) (fun j => continuous_const.mul (hcoeff (j-b)).norm)
    weight_summable (fun j x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_nonneg j) (norm_nonneg _))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (coeff_bound (f:=phaseExp (budgetPhase x)) (fun t => (phaseExp_norm _ t).le) (j-b)) (weight_nonneg j)

def embedBudget {Z : ℝ} (p : Phase) (hp : p.cost ≤ Z) : InBudget Z := by
  have hp₀ := p.cost_nonneg
  let x : BudgetBox Z := ⟨⟨p.cost,⟨hp₀,hp⟩⟩, fun j => ⟨p.seq j,by
    have hS := p.weighted.sum_le_tsum ({j}:Finset ℤ)
      (fun i _ => mul_nonneg (KAM.I.Wiener.weight_pos s i).le (norm_nonneg _))
    change (∑ i ∈ ({j}:Finset ℤ), KAM.I.Wiener.weight s i*‖p.seq i‖) ≤ p.cost at hS
    rw [Finset.sum_singleton] at hS
    have hj := KAM.I.Wiener.weight_ge_one (r:=s) (by norm_num [s,r]) j
    have hi : ‖p.seq j‖ ≤ KAM.I.Wiener.weight s j*‖p.seq j‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj (norm_nonneg (p.seq j))
    exact mem_closedBall_zero_iff.mpr (hi.trans (hS.trans hp))
  ⟩⟩
  refine ⟨x,p.real,p.mean_zero,fun S => ?_⟩
  exact p.weighted.sum_le_tsum S (fun i _ => mul_nonneg (KAM.I.Wiener.weight_pos s i).le (norm_nonneg _))

theorem embedded_cost {Z : ℝ} (p : Phase) (hp : p.cost ≤ Z) :
    boxCost (embedBudget p hp).val = p.cost := rfl

theorem embedded_phase {Z : ℝ} (p : Phase) (hp : p.cost ≤ Z) :
    budgetPhase (embedBudget p hp) = p := by
  cases p
  rfl

end KAM.III.Profile
