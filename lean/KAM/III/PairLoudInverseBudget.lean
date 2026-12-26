import KAM.III.PairLoudBudgetOps

noncomputable section
namespace KAM.III.History.Loud

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IteratedBudget.fderiv_right {n : ℕ} {f : E → ℝ} {B : ℝ}
    (hf : IteratedBudget (n+1) B f) : IteratedBudget n B (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by rw [Nat.cast_succ]),fun j hj x => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hf.2 _ (Nat.succ_le_succ hj) _

theorem IteratedBudget.of_deriv {n : ℕ} {f : E → ℝ} {B C : ℝ}
    (hf : ContDiff ℝ (n+1:ℕ) f) (hzero : ∀ x, ‖f x‖ ≤ B)
    (h : IteratedBudget n C (fderiv ℝ f)) : IteratedBudget (n+1) (max B C) f := by
  refine ⟨hf,fun j hj x => ?_⟩
  cases j with
  | zero => exact (by simpa only [norm_iteratedFDeriv_zero] using hzero x :
      ‖iteratedFDeriv ℝ 0 f x‖ ≤ B).trans (le_max_left _ _)
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact (h.2 _ (Nat.le_of_succ_le_succ hj) _).trans (le_max_right _ _)

theorem IteratedBudget.recip {n : ℕ} (Crec : ℝ)
    (hrec : ∀ j ≤ n, ∀ x : ℝ, |x| ≤ 1/2 → ‖iteratedFDeriv ℝ j boundedRecip x‖ ≤ Crec)
    {f : E → ℝ} {D : ℝ} (hf : IteratedBudget n D f) (hD : 1 ≤ D)
    (hrange : ∀ x, |f x| ≤ 1/2) :
    IteratedBudget n (n.factorial*D^n*Crec) (fun x => (1+f x)⁻¹) := by
  rw [show (fun x => (1+f x)⁻¹)=boundedRecip ∘ f from
    funext (fun x => (boundedRecip_eq (hrange x)).symm)]
  refine ⟨(boundedRecip_contDiff n).comp hf.1,fun j hj x => ?_⟩
  have hDj : ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i := by
    intro i hi hij
    exact (hf.2 i (hij.trans hj) x).trans (by simpa using pow_le_pow_right₀ hD hi)
  have H := norm_iteratedFDeriv_comp_le (boundedRecip_contDiff n) hf.1
    (by exact_mod_cast hj) x (fun i hi => hrec i (hi.trans hj) (f x) (hrange x)) hDj
  have hC := (norm_nonneg _).trans (hrec 0 (Nat.zero_le n) 0 (by norm_num))
  have hfact : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  refine H.trans ?_
  calc
    _ = (j.factorial:ℝ)*D^j*Crec := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hfact (pow_le_pow_right₀ hD hj) (pow_nonneg (zero_le_one.trans hD) _) (by positivity)) hC

/-- Fixed-order inverse profile bound, uniform over all amplitudes and
all lattice vectors satisfying the smallness bound. -/
theorem inverse_iterated_budget (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ν : E) (v s : E → ℝ) (B : ℝ),
      IteratedBudget n B v → ContDiff ℝ n s →
      B*‖ν‖ ≤ 1/2 → (∀ x, s x = -v (inverseShift ν s x)) → IteratedBudget n (C*B) s := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,fun ν v s B hv hs _ he => ⟨hs,fun j hj x => ?_⟩⟩
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero,he,norm_neg,one_mul]
    simpa only [norm_iteratedFDeriv_zero] using hv.2 0 le_rfl (inverseShift ν s x)
  | succ n ih =>
    obtain ⟨C,hC,hi⟩ := ih
    obtain ⟨Crec,hCrec,hr⟩ := boundedRecip_local_budget n
    let D := 1+C/2
    let G := n.factorial*D^n
    let D' := max 1 (G/2)
    let H := n.factorial*(D')^n*Crec
    let K := max 1 (binomBudget n*H*G)
    have hD : 1 ≤ D := by dsimp [D]; linarith only [hC]
    have hG : 0 ≤ G := by dsimp [G]; positivity
    refine ⟨K,le_max_left _ _,fun ν v s B hv hs hb he => ?_⟩
    have hB := hv.nonneg
    have hvs : IteratedBudget n B v :=
      ⟨hv.1.of_le (by norm_cast; omega),fun j hj x => hv.2 j (by omega) x⟩
    have hss : ContDiff ℝ n s := hs.of_le (by norm_cast; omega)
    have hlow := hi ν v s B hvs hss hb he
    have hshift : ContDiff ℝ n (inverseShift ν s) := by
      unfold inverseShift
      exact contDiff_id.add (hss.smul contDiff_const)
    have hpos : ∀ j, 1 ≤ j → j ≤ n → ∀ x,
        ‖iteratedFDeriv ℝ j (inverseShift ν s) x‖ ≤ D := by
      intro j hj hj' x
      refine (hlow.shift_positive ν j hj hj' x).trans ?_
      calc
        _ = 1+C*(B*‖ν‖) := by ring
        _ ≤ _ := by
          dsimp [D]
          linarith only [mul_le_mul_of_nonneg_left hb (zero_le_one.trans hC)]
    let u := (fun x => fderiv ℝ v x ν) ∘ inverseShift ν s
    let v' := (fderiv ℝ v) ∘ inverseShift ν s
    have hu : IteratedBudget n D' u := by
      apply ((hv.direction ν).comp hshift hD hpos).mono
      calc
        _ = G*(B*‖ν‖) := rfl
        _ ≤ G/2 := by linarith only [mul_le_mul_of_nonneg_left hb hG]
        _ ≤ _ := le_max_right _ _
    have hv' : IteratedBudget n (G*B) v' := hv.fderiv_right.comp hshift hD hpos
    have hu₀ (x : E) : |u x| ≤ 1/2 := by
      have hd := hv.2 1 (by omega) (inverseShift ν s x)
      rw [norm_iteratedFDeriv_one] at hd
      exact (((fderiv ℝ v (inverseShift ν s x)).le_opNorm ν).trans
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _))).trans hb
    have hcoeff : IteratedBudget n H (fun x => - (1+u x)⁻¹) :=
      (IteratedBudget.recip Crec hr hu (le_max_left _ _) hu₀).neg
    have hrel : ∀ x, fderiv ℝ s x=(- (1+u x)⁻¹) • v' x := by
      intro x
      exact inverse_derivative_formula ν (hv.1.differentiable (by norm_cast) _)
        (hs.differentiable (by norm_cast) _) he
        (by have p := (abs_le.mp (hu₀ x)).1; change 1+u x ≠ 0; linarith only [p])
    have hI : IteratedBudget n (binomBudget n*H*(G*B)) (fderiv ℝ s) := by
      rw [funext hrel]
      exact hcoeff.smul hv'
    apply (IteratedBudget.of_deriv hs (B:=B) (fun x => ?_) hI).mono
    · apply max_le
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (binomBudget n*H*G)) hB
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right 1 (binomBudget n*H*G)) hB
    · rw [he,norm_neg]
      simpa only [norm_iteratedFDeriv_zero] using hv.2 0 (Nat.zero_le _) (inverseShift ν s x)

end
end KAM.III.History.Loud
