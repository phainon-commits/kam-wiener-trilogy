import KAM.I.FormalSourceBudget
import KAM.I.FormalMarkedBudget

namespace KAM.I.Coeff.Laurent

theorem WeightedRows.raiseWeights {w v : Fin n → ℝ} {B : ℝ} {f : Modes (Jet ℂ n)}
    (hf : WeightedRows w B f) (hB : 0 ≤ B) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, w i ≤ v i) : WeightedRows v B f := by
  have he {d : ℕ} (S : Mask d) (a b : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i)
      (hab : ∀ i, a i ≤ b i) : S.productWeight a ≤ S.productWeight b := by
    induction S with
    | empty => exact le_rfl
    | snoc S bit ih =>
      have hh := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
        (fun i => ha _) (fun i => hab _)
      cases bit
      · simpa only [Mask.productWeight, Bool.false_eq_true, if_false, mul_one] using hh
      · simp only [Mask.productWeight, if_true]
        exact mul_le_mul hh (hab _) (ha _) (S.productWeight_nonneg _ (fun i => (ha _).trans (hab _)))
  intro S j
  exact (hf S j).trans (mul_le_mul_of_nonneg_left (he S w v hw h) hB)

theorem HasMomentum.lift {k : Fin (n+1) → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum (fun i => k i.castSucc) f) :
    HasMomentum k (scalarMap (liftLabel n) f) := by
  intro S j hj
  cases S with
  | snoc S b =>
    rw [scalarMap_coeff]
    cases b with
    | false =>
      change S.coefficient (f.coeff j)=0
      exact hf S j (by simpa [Mask.momentum] using hj)
    | true =>
      change S.coefficient (0 : Jet ℂ n)=0
      exact S.coefficient_zero

theorem WeightedRows.lift {w : Fin (n+1) → ℝ} {B : ℝ} {f : Modes (Jet ℂ n)}
    (hf : WeightedRows (fun i => w i.castSucc) B f) (hB : 0 ≤ B)
    (hw : ∀ i, 0 ≤ w i) :
    WeightedRows w B (scalarMap (liftLabel n) f) := by
  intro S j
  cases S with
  | snoc S b =>
    rw [scalarMap_coeff]
    cases b with
    | false =>
      change ‖S.coefficient (f.coeff j)‖ ≤ B*(S.snoc false).productWeight w
      simpa only [Mask.productWeight, Bool.false_eq_true, if_false,mul_one] using hf S j
    | true =>
      change ‖S.coefficient (0 : Jet ℂ n)‖ ≤ B*(S.snoc true).productWeight w
      rw [S.coefficient_zero,norm_zero]
      exact mul_nonneg hB ((S.snoc true).productWeight_nonneg w hw)

theorem WeightedRows.shift {k : Fin n → ℤ} {w : Fin n → ℝ} {B : ℝ}
    {h : Modes (Jet ℂ n)} (hg : HasMomentum k h) (hf : WeightedRows w B h)
    (z : ℂˣ) (hz : ‖(z : ℂ)‖=1) :
    WeightedRows w B ((scalarCharacter z n).shift h) := by
  unfold Character.shift
  change WeightedRows w B (multiplier (fun j => embedScalar n (↑(z^j) : ℂ)) h)
  have hunit (j : ℤ) : ‖(↑(z^j) : ℂ)‖ ≤ 1 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hz, one_zpow]
  simpa only [one_mul] using
    hg.offset_zero.multiplier_budget w B 1 hf zero_le_one _ (fun S => hunit (0+S.momentum k))

theorem HasMomentum.shift {k : Fin n → ℤ} {h : Modes (Jet ℂ n)}
    (hf : HasMomentum k h) (z : ℂˣ) :
    HasMomentum k ((scalarCharacter z n).shift h) := by
  unfold Character.shift
  exact hf.embed_multiplier (fun j => (↑(z^j) : ℂ))

end KAM.I.Coeff.Laurent
