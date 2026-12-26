import KAM.III.PairQuietRotationTail
import KAM.III.SignedCurvature
import KAM.III.PairQuietPrefix

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set
theorem quiet_slope_ratio {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false) {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hf₁ : ‖f‖ ≤ 1) {N m : ℕ} (hN₀ : 0 < N)
    (hN : (N:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ))
    {ξ : ℝ} (hx : Slow.budget ((m+1:ℕ):ℝ) ξ) (hξ : 0.01 ≤ ξ) (hm : 1 ≤ m) (t : ℝ) :
    |slopeRatio (fun n => evalJet (slope (axisPrefix ω f N)) n t) m| ≤
      (2*Slow.constant (m+1))*(((blocks j).P.curr:ℝ)^ξ) := by
  let u := axisPrefix ω f N
  have hsol := Relative.prefix_solution reg hw hf hN₀
  change Solution ω ((1/32:ℝ)/N) _ u at hsol
  have hρ : (0:ℝ) ≤ (1/32:ℝ)/N := by positivity
  have hA : evalJet (slope u) 0 t = physicalSlope u t := by
    rw [evalJet,fourierJet_zero,eval_slope hsol.deriv (z := (t:ℂ)) (by simpa using hρ),
      Complex.add_re,Complex.one_re]
    rfl
  have hAm := physicalSlope_ge hsol hρ t
  have hpos : 0 < physicalSlope u t := by linarith
  obtain ⟨hJ,hJ'⟩ := h.quiet_moment j hq reg hf hN hx (.inr hξ)
  have hJ_eq (n : ℕ) : Slow.jet n u = fourierJet n u := by
    induction n with
    | zero => simp [Slow.jet]
    | succ n ih =>
      rw [fourierJet_succ]
      change D (Slow.jet n u) = D (fourierJet n u)
      rw [ih]
  have hval : fourierJet m (Newton.slope u) = Slow.jet (m+1) u := by
    rw [hJ_eq]
    funext k
    by_cases hk : k=0
    · subst k
      have hm' : m ≠ 0 := Nat.ne_of_gt hm
      simp [fourierJet,Coeff.diagonal_apply,mode,hm',zero_pow]
    · simp [fourierJet,Newton.slope,Coeff.diagonal_apply,unit,spike,hk,pow_succ]
      ring
  have heval : |evalJet (slope u) m t| ≤ Slow.constant (m+1)*((blocks j).P.curr:ℝ)^ξ := by
    unfold evalJet
    rw [hval]
    exact (Complex.abs_re_le_norm _).trans ((hJ.eval_bound (by simpa only [Complex.ofReal_im,abs_zero] using (Relative.width_pos hN₀).le)).trans
      (hJ'.trans (mul_le_of_le_one_right
        (mul_nonneg (Slow.constant_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hf₁)))
  change |evalJet (Newton.slope u) m t/evalJet (Newton.slope u) 0 t| ≤ _
  rw [abs_div,hA,abs_of_pos hpos,div_le_iff₀ hpos]
  exact heval.trans ((mul_le_mul_of_nonneg_left hAm
    (show 0 ≤ (2*Slow.constant (m+1))*(((blocks j).P.curr:ℝ)^ξ) by
      have := Slow.constant_pos (m+1); positivity)).trans_eq' (by ring))

theorem quiet_curvature_bounds {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false) {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hf₁ : ‖f‖ ≤ 1) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ)) (t : ℝ) :
    let u := axisPrefix ω f N
    let P := ((blocks j).P.curr:ℝ)
    |physicalCurvatureJet u 0 t| ≤ curvatureCost₀*P^(0.0484:ℝ) ∧
      |physicalCurvatureJet u 1 t| ≤ curvatureCost₁*P^(0.14:ℝ) ∧
      |physicalCurvatureJet u 2 t| ≤ curvatureCost₂*P^(0.496:ℝ) := by
  let P := ((blocks j).P.curr:ℝ)
  let u := axisPrefix ω f N
  let a := fun n => evalJet (slope u) n t
  have hP : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp := zero_lt_one.trans_le hP
  have R₂ := Slow.constant_pos 2
  have R₃ := Slow.constant_pos 3
  have R₄ := Slow.constant_pos 4
  have h₁ : |slopeRatio a 1| ≤ (2*Slow.constant 2)*P^(0.0484:ℝ) :=
    quiet_slope_ratio h reg j hq hf hf₁ hN₀ hN (show Slow.budget (((1+1:ℕ):ℝ)) _ by exact Slow.budget_two) (by norm_num) (by norm_num) t
  have h₂ : |slopeRatio a 2| ≤ (2*Slow.constant 3)*P^(0.14:ℝ) :=
    quiet_slope_ratio h reg j hq hf hf₁ hN₀ hN (show Slow.budget (((2+1:ℕ):ℝ)) _ by exact Slow.budget_three) (by norm_num) (by norm_num) t
  have h₃ : |slopeRatio a 3| ≤ (2*Slow.constant 4)*P^(0.496:ℝ) :=
    quiet_slope_ratio h reg j hq hf hf₁ hN₀ hN (show Slow.budget (((3+1:ℕ):ℝ)) _ by exact Slow.budget_four) (by norm_num) (by norm_num) t
  have powbudget {e e' : ℝ} (he : e ≤ e') := pow_order hP he
  change |slopeRatio a 1| ≤ _ ∧ |slopeRatio a 2-(slopeRatio a 1)^2| ≤ _ ∧
    |slopeRatio a 3-3*slopeRatio a 1*slopeRatio a 2+2*(slopeRatio a 1)^3| ≤ _
  refine ⟨h₁,?_,?_⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_pow]
    have hpow : |slopeRatio a 1|^2 ≤ (2*Slow.constant 2)^2*P^(0.14:ℝ) := by
      refine (pow_le_pow_left₀ (abs_nonneg _) h₁ 2).trans ?_
      rw [mul_pow,show (P^(0.0484:ℝ))^2=P^(0.0484*2:ℝ) by
        rw [← Real.rpow_two,← Real.rpow_mul hp.le]]
      exact mul_le_mul_of_nonneg_left (powbudget (by norm_num)) (sq_nonneg _)
    exact (add_le_add h₂ hpow).trans_eq (by unfold curvatureCost₁; ring)
  · have Hmix : |3*slopeRatio a 1*slopeRatio a 2| ≤
        (3*(2*Slow.constant 2)*(2*Slow.constant 3))*P^(0.496:ℝ) := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      have H := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤3))
        h₂ (abs_nonneg _) (by positivity)
      refine H.trans ?_
      rw [show 3*(2*Slow.constant 2*P^(0.0484:ℝ))*(2*Slow.constant 3*P^(0.14:ℝ)) =
        (3*(2*Slow.constant 2)*(2*Slow.constant 3))*(P^(0.0484:ℝ)*P^(0.14:ℝ)) by ring,
        ← Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left (powbudget (by norm_num)) (by positivity)
    have Hcub : |2*(slopeRatio a 1)^3| ≤ 2*(2*Slow.constant 2)^3*P^(0.496:ℝ) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) h₁ 3).trans ?_) (by norm_num)
      rw [mul_pow,show (P^(0.0484:ℝ))^3=P^(0.0484*3:ℝ) by
        rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]; norm_num]
      exact mul_le_mul_of_nonneg_left (powbudget (by norm_num)) (by positivity)
    exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₃ Hmix)) Hcub).trans_eq
      (by unfold curvatureCost₂; dsimp [P]; ring))

theorem quiet_curvature_lipschitz {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hq : (blocks j).loud=false) {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hf₁ : ‖f‖ ≤ 1) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ)) :
    let u := axisPrefix ω f N
    let P := ((blocks j).P.curr:ℝ)
    (∀ x y, |logCurvature u x-logCurvature u y| ≤ curvatureCost₁*P^(0.14:ℝ)*|x-y|) ∧
      (∀ x y, |deriv (logCurvature u) x-deriv (logCurvature u) y| ≤
        curvatureCost₂*P^(0.496:ℝ)*|x-y|) := by
  let u := axisPrefix ω f N
  let P := ((blocks j).P.curr:ℝ)
  have hsol := Relative.prefix_solution reg hw hf hN₀
  change Solution ω ((1/32:ℝ)/N) _ u at hsol
  have hρ : 0 < (1/32:ℝ)/N := by positivity
  have hbase : physicalCurvatureJet u 0 = logCurvature u :=
    funext (physicalCurvatureJet_zero hsol.deriv hρ.le)
  have hder (k : ℕ) (hk : k ≤ 2) (z : ℝ) :
      HasDerivAt (physicalCurvatureJet u k) (physicalCurvatureJet u (k+1) z) z :=
    physicalCurvatureJet_hasDeriv hρ hsol.deriv
      ((by norm_num : (0:ℝ)<1/2).trans_le (physicalSlope_ge hsol hρ.le z)) hk
  have hderiv : deriv (logCurvature u) = physicalCurvatureJet u 1 := by
    rw [← hbase]
    exact funext fun z => (hder 0 (by norm_num) z).deriv
  have H (k : ℕ) (hk : k ≤ 2) (L : ℝ)
      (hL : ∀ z, |physicalCurvatureJet u (k+1) z| ≤ L) (x y : ℝ) :
      |physicalCurvatureJet u k x-physicalCurvatureJet u k y| ≤ L*|x-y| := by
    have hv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hder k hk z).hasDerivWithinAt)
      (fun z _ => by simpa only [Real.norm_eq_abs] using hL z) (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using hv
  constructor
  · rw [← hbase]
    exact H 0 (by norm_num) (curvatureCost₁*P^(0.14:ℝ))
      (fun z => (quiet_curvature_bounds h reg j hq hf hf₁ hN₀ hN z).2.1)
  · rw [hderiv]
    exact H 1 (by norm_num) (curvatureCost₂*P^(0.496:ℝ))
      (fun z => (quiet_curvature_bounds h reg j hq hf hf₁ hN₀ hN z).2.2)
end KAM.III.History
