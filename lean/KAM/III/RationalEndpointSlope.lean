import KAM.III.RationalEndpointAtoms

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip Finset Set FastExpr

namespace Flow.EndpointJets
variable {u v : Strip.Seq} {P U C : ℝ} (J : Flow.EndpointJets u v U P C)
include J

theorem scaled_slope_difference (hU : 0 < U) {R x y : ℝ}
    (hR : P^(0.14:ℝ) ≤ U*R)
    (hA : ∀ t ∈ Icc (min x y) (max x y), |Flow.slopeJet u 1 t| ≤ C*R)
    (k : ℕ) (hk : k ≤ 5) :
    |Flow.slopeJet u k y/U^k-Flow.slopeJet u k x/U^k| ≤ C*R* |y-x| := by
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  apply rational_jet_secant (x := x) (y := y) (f := fun t => Flow.slopeJet u k t/U^k) (d := fun t => Flow.slopeJet u (k+1) t/U^k)
  · exact fun t => (J.dA k t).div_const (U^k)
  intro t ht
  rw [abs_div,abs_of_pos (pow_pos hU _)]
  apply (div_le_iff₀ (pow_pos hU _)).2
  cases k with
  | zero => simpa only [pow_zero,mul_one] using hA t ht
  | succ k =>
    refine (J.rest k (by omega) t).trans ((mul_le_mul_of_nonneg_left hR (by positivity)).trans_eq ?_)
    rw [pow_succ U k]
    ring

theorem scaled_fast_difference (hU : 0 < U) (k : ℕ) (hk : k ≤ 5) (x y : ℝ) :
    |Flow.liftJet v (k+1) y/U^k-Flow.liftJet v (k+1) x/U^k| ≤
      C*P^(0.4950501:ℝ)* |y-x| := by
  apply rational_jet_secant (x := x) (y := y) (f := fun t => Flow.liftJet v (k+1) t/U^k) (d := fun t => Flow.liftJet v (k+2) t/U^k)
  · exact fun t => (J.dψ (k+1) t).div_const (U^k)
  intro t _
  rw [abs_div,abs_of_pos (pow_pos hU _)]
  exact (div_le_iff₀ (pow_pos hU _)).2 ((J.chart k hk t).trans_eq (by ring))

theorem fast_slope_jets (hP : 1 ≤ P) (hU : P^(0.4950501:ℝ) ≤ U) {ν τ X s z R : ℝ}
    (hν : 0 < ν) (hR : 0 ≤ R) (hR' : P^(0.14:ℝ) ≤ U*R)
    (hA : let x := X+Flow.liftJet v 0 (z/U)
      let y := X+τ+Flow.liftJet v 0 (z/U+s)
      ∀ t ∈ Icc (min x y) (max x y), |Flow.slopeJet u 1 t| ≤ C*R)
    (k : ℕ) (hk : k ≤ 5) :
    let δ := τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U)
    |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s k z| ≤
      rationalJetCost C*(U/ν)*(R* |δ|+P^(0.4950501:ℝ)* |s|) := by
  let x := X+Flow.liftJet v 0 (z/U)
  let y := X+τ+Flow.liftJet v 0 (z/U+s)
  let δ := τ+Flow.liftJet v 0 (z/U+s)-Flow.liftJet v 0 (z/U)
  let b₀ := z/U
  let b₁ := z/U+s
  let E := R* |δ|+P^(0.4950501:ℝ)* |s|
  let e := derivativeProduct k
  have hUp := zero_lt_one.trans_le ((Real.one_le_rpow hP (by norm_num : (0:ℝ)≤0.4950501)).trans hU)
  have hC : 0 ≤ C := zero_le_one.trans J.positive
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hδ : y-x=δ := by dsimp [x,y,δ]; ring
  have hb : b₁-b₀=s := by dsimp [b₁,b₀]; ring
  have ha (n : ℕ) (hn : n ≤ e.order) :
      |Flow.slopeJet u n y/U^n-Flow.slopeJet u n x/U^n| ≤ C*E := by
    refine (J.scaled_slope_difference hUp hR' hA n (hn.trans ((derivativeProduct_order k).trans hk))).trans ?_
    rw [hδ]
    dsimp [E]
    nlinarith only [mul_nonneg hC (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hP) (0.4950501:ℝ)) (abs_nonneg s))]
  have hfast (n : ℕ) (hn : n ≤ e.order) :
      |Flow.liftJet v (n+1) b₁/U^n-Flow.liftJet v (n+1) b₀/U^n| ≤ C*E := by
    refine (J.scaled_fast_difference hUp n (hn.trans ((derivativeProduct_order k).trans hk)) b₀ b₁).trans ?_
    rw [hb]
    dsimp [E]
    nlinarith only [mul_nonneg hC (mul_nonneg hR (abs_nonneg δ))]
  have hslow (x : ℝ) (n : ℕ) (hn : n ≤ e.order) :
      |Flow.slopeJet u n x/U^n| ≤ 2*C :=
    J.scaled_slope_atoms hP hU n (hn.trans ((derivativeProduct_order k).trans hk)) x
  have hfast₀ (x : ℝ) (n : ℕ) (hn : n ≤ e.order) :
      |Flow.liftJet v (n+1) x/U^n| ≤ 2*C :=
    J.scaled_fast_atoms hP hU n (hn.trans ((derivativeProduct_order k).trans hk)) x
  have H := e.eval_difference (by positivity : 0 ≤ 2*C) (mul_nonneg hC hE)
    (hslow x) (hslow y) (hfast₀ b₀) (hfast₀ b₁) ha hfast
  have hlip : e.lip (2*C) ≤ ∑ i ∈ range 6, (derivativeProduct i).lip (2*C) :=
    single_le_sum (fun i _ => (derivativeProduct i).lip_nonneg (by positivity)) (mem_range.mpr (by omega))
  change |fastSlopeJet (Flow.slopeJet u) (Flow.liftJet v) U ν τ X s k z| ≤ rationalJetCost C*(U/ν)*E
  unfold fastSlopeJet
  rw [abs_mul,abs_of_pos (div_pos hUp hν)]
  have H' : |e.eval (fun n => normalizedSlowJet (Flow.slopeJet u) (Flow.liftJet v) U (X+τ) s n z)
      (fun n => normalizedFastJet (Flow.liftJet v) U s n z) -
      e.eval (fun n => normalizedSlowJet (Flow.slopeJet u) (Flow.liftJet v) U X 0 n z)
      (fun n => normalizedFastJet (Flow.liftJet v) U 0 n z)| ≤ (C*E)*e.lip (2*C) := by
    simpa only [normalizedSlowJet,normalizedFastJet,b₀,b₁,x,y,add_zero] using H
  refine (mul_le_mul_of_nonneg_left H' (div_nonneg hUp.le hν.le)).trans ?_
  calc
    _ = ((U/ν)*(C*E))*e.lip (2*C) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlip
      (by positivity : 0 ≤ (U/ν)*(C*E))).trans_eq (by unfold rationalJetCost; ring)
end Flow.EndpointJets
end KAM.III
