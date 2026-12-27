import KAM.Supplement.AngleArithmetic
import KAM.Supplement.AngleFine
import KAM.Supplement.AngleRotation
import KAM.III.SignedCurvature
import KAM.III.SignedPhaseError
import KAM.III.SignedPhysicalProxy
import KAM.III.SignedPhysicalReturns
import KAM.III.SignedChordRotation
import KAM.III.SignedFineSupport
import KAM.III.SignedTaylorApprox

/-! Signed-cell angle, return and phase-approximation estimates. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

theorem signed_slope_ratioR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hf₁ : ‖f‖ ≤ 1) {N m : ℕ} (hN₀ : 0 < N)
    (hN : (N:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ))
    {ξ : ℝ} (hx : Slow.budgetR ((m+1:ℕ):ℝ) ξ) (hm : 1 ≤ m) (t : ℝ) :
    |slopeRatio (fun n => evalJet (slope (axisPrefix ω f N)) n t) m| ≤
      (2*Slow.constant (m+1))*((h.P (j+1):ℝ)^ξ) := by
  let u := axisPrefix ω f N
  have hsol := Relative.prefix_solutionR reg hw hf hN₀
  change Solution ω ((1/32:ℝ)/N) _ u at hsol
  have hρ : (0:ℝ) ≤ (1/32:ℝ)/N := by positivity
  have hA : evalJet (slope u) 0 t = physicalSlope u t := by
    rw [evalJet,fourierJet_zero,eval_slope hsol.deriv (z := (t:ℂ)) (by simpa using hρ),
      Complex.add_re,Complex.one_re]
    rfl
  have hAm := physicalSlope_ge hsol hρ t
  have hpos : 0 < physicalSlope u t := by linarith
  obtain ⟨hJ,hJ'⟩ := Slow.slow_momentR h reg j hf hN hx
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
  have heval : |evalJet (slope u) m t| ≤ Slow.constant (m+1)*(h.P (j+1):ℝ)^ξ := by
    unfold evalJet
    rw [hval]
    exact (Complex.abs_re_le_norm _).trans ((hJ.eval_bound (by simpa only [Complex.ofReal_im,abs_zero] using (Relative.width_pos hN₀).le)).trans
      (hJ'.trans (mul_le_of_le_one_right
        (mul_nonneg (Slow.constant_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hf₁)))
  change |evalJet (Newton.slope u) m t/evalJet (Newton.slope u) 0 t| ≤ _
  rw [abs_div,hA,abs_of_pos hpos,div_le_iff₀ hpos]
  exact heval.trans ((mul_le_mul_of_nonneg_left hAm
    (show 0 ≤ (2*Slow.constant (m+1))*((h.P (j+1):ℝ)^ξ) by
      have := Slow.constant_pos (m+1); positivity)).trans_eq' (by ring))

theorem signed_curvature_boundsR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hf₁ : ‖f‖ ≤ 1) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (t : ℝ) :
    let u := axisPrefix ω f N
    let P := (h.P (j+1):ℝ)
    |physicalCurvatureJet u 0 t| ≤ curvatureCost₀*P^(0.0484:ℝ) ∧
      |physicalCurvatureJet u 1 t| ≤ curvatureCost₁*P^(0.14:ℝ) ∧
      |physicalCurvatureJet u 2 t| ≤ curvatureCost₂*P^(0.496:ℝ) := by
  let P := (h.P (j+1):ℝ)
  let u := axisPrefix ω f N
  let a := fun n => evalJet (slope u) n t
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have R₂ := Slow.constant_pos 2
  have R₃ := Slow.constant_pos 3
  have R₄ := Slow.constant_pos 4
  have h₁ : |slopeRatio a 1| ≤ (2*Slow.constant 2)*P^(0.0484:ℝ) :=
    signed_slope_ratioR h reg j hf hf₁ hN₀ hN (show Slow.budgetR (((1+1:ℕ):ℝ)) _ by exact Slow.budget_twoR) (by norm_num) t
  have h₂ : |slopeRatio a 2| ≤ (2*Slow.constant 3)*P^(0.14:ℝ) :=
    signed_slope_ratioR h reg j hf hf₁ hN₀ hN (show Slow.budgetR (((2+1:ℕ):ℝ)) _ by exact Slow.budget_threeR) (by norm_num) t
  have h₃ : |slopeRatio a 3| ≤ (2*Slow.constant 4)*P^(0.496:ℝ) :=
    signed_slope_ratioR h reg j hf hf₁ hN₀ hN (show Slow.budgetR (((3+1:ℕ):ℝ)) _ by exact Slow.budget_fourR) (by norm_num) t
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

theorem signed_curvature_lipschitzR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hf₁ : ‖f‖ ≤ 1) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) :
    let u := axisPrefix ω f N
    let P := (h.P (j+1):ℝ)
    (∀ x y, |logCurvature u x-logCurvature u y| ≤ curvatureCost₁*P^(0.14:ℝ)*|x-y|) ∧
      (∀ x y, |deriv (logCurvature u) x-deriv (logCurvature u) y| ≤
        curvatureCost₂*P^(0.496:ℝ)*|x-y|) := by
  let u := axisPrefix ω f N
  let P := (h.P (j+1):ℝ)
  have hsol := Relative.prefix_solutionR reg hw hf hN₀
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
      (fun z => (signed_curvature_boundsR h reg j hf hf₁ hN₀ hN z).2.1)
  · rw [hderiv]
    exact H 1 (by norm_num) (curvatureCost₂*P^(0.496:ℝ))
      (fun z => (signed_curvature_boundsR h reg j hf hf₁ hN₀ hN z).2.2)

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

theorem signed_phase_error_budgetR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {z : Ledger.Point} (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    {M δ θ B Λ x ζ : ℝ} (hM : 2 ≤ M) (he : Real.exp 1 ≤ M) (hδ : 0 < δ) (hΛ : 0 < Λ)
    (hζ₀ : 0 ≤ ζ) (hM₀ : curvatureCost₀ ≤ M)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hδmax : δ ≤ M*(h.P (j+1):ℝ)^(z.mu/100000-0.5))
    (hB₀ : B ≠ 0) (hB : |B| ≤ M*(h.P (j+1):ℝ)^z.sExp)
    (hθ₀ : θ ≠ 0) (hθ : |θ| ≤ M*(h.P (j+1):ℝ)^(-z.widthExp-ζ))
    (hΛ' : Λ ≤ M*(h.P (j+1):ℝ)^z.hiExp)
    (hcoarse :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ t ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u t-B| ≤ |B|/2)
    (hFine :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      |chordLog u δ x-B| ≤ M*(h.P (j+1):ℝ)^(-z.betaExp)) :
    let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
    |Λ*signedDifference θ (physicalSlope u) x*(chordExp δ (chordLog u δ x)-chordExp δ B)| ≤
      (4*M^5)*(h.P (j+1):ℝ)^(-2*z.shiftExp-0.00035) := by
  let P := (h.P (j+1):ℝ)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let c := logCurvature u
  let A := physicalSlope u
  let b := chordLog u δ
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hMp : 0 < M := by linarith
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by norm_num))
  have hN' : (N:ℝ) ≤ P^(0.49999:ℝ) := Nat.floor_le (pow_pos_of_large hP _).le
  have hU := Relative.prefix_solutionR reg hw hf hN
  change Solution ω ((1/32:ℝ)/N) _ u at hU
  have hρ : 0 < (1/32:ℝ)/N := by positivity
  have hδSmall {s v : ℝ} (hs : z.mu/100000-0.5+s ≤ -(0.0001:ℝ)) (h : |v| ≤ M*P^s) : |δ*v| ≤ 1 := by
    have hMpow : M^2 ≤ P^(0.0001:ℝ) :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ M) (by norm_num : (2:ℕ) ≤ 10)).trans
        ((le_mul_of_one_le_left (pow_nonneg hMp.le 10) (by norm_num : (1:ℝ) ≤ 128)).trans hBig)
    rw [abs_mul,abs_of_pos hδ]
    refine (mul_le_mul hδmax h (abs_nonneg _) (by positivity)).trans ?_
    rw [show (M*P^(z.mu/100000-0.5))*(M*P^s) =
      M^2*(P^(z.mu/100000-0.5)*P^s) by ring,← Real.rpow_add hp]
    refine (mul_le_mul hMpow (pow_order hP hs) (by positivity) (pow_pos_of_large hP _).le).trans_eq ?_
    rw [← Real.rpow_add hp,show (0.0001:ℝ)+(-0.0001)=0 by norm_num,Real.rpow_zero]
  have hμ := (Ledger.all_bounds hz).mu.2
  have hδB := hδSmall (by linarith [(ledger_s_bounds hz).2]) hB
  have hbN : |b x| ≤ M*P^(0.0484:ℝ) := by
    refine signed_chord_mv hδ (fun y _ => logSlope_hasDeriv hU hρ y) (fun y _ => ?_)
    have H := (signed_curvature_boundsR h reg j hf hf₁ hN hN' y).1
    rw [physicalCurvatureJet_zero hU.deriv hρ.le] at H
    exact H.trans (mul_le_mul_of_nonneg_right hM₀ (pow_pos_of_large hP _).le)
  have hδb := hδSmall (by linarith) hbN
  obtain ⟨v,hv,hve⟩ := signed_slope_factor (a := 1/2) (M := 2) hθ₀ hB₀ (by norm_num)
    (fun y _ => physicalSlope_hasDeriv hU hρ y)
    (fun y hy => ⟨⟨physicalSlope_ge hU hρ.le y,physicalSlope_le_two hU hρ.le y⟩,hcoarse y hy⟩)
  have hΔA : |signedDifference θ A x| ≤ 4*|B| *|θ| := by
    rw [hve,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ v by linarith [hv.1])]
    calc
      _ ≤ (|B| *|θ|)*4 := mul_le_mul_of_nonneg_left (by linarith [hv.2]) (by positivity)
      _ = _ := by ring
  have H := signed_phase_accuracy hδ hδB hδb hΛ.le hΔA hFine
  refine H.trans ?_
  let p := z.hiExp+z.sExp+(-z.widthExp-ζ)+(-z.betaExp)
  calc
    _ ≤ (M*P^z.hiExp)*(4*(M*P^z.sExp)*(M*P^(-z.widthExp-ζ)))*
        (M*(M*P^(-z.betaExp))) := by gcongr
    _ = (4*M^5)*P^p := by
      rw [show (M*P^z.hiExp)*(4*(M*P^z.sExp)*(M*P^(-z.widthExp-ζ)))*
        (M*(M*P^(-z.betaExp))) = (4*M^5)*(P^z.hiExp*P^z.sExp*P^(-z.widthExp-ζ)*P^(-z.betaExp)) by ring,
        ← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP (by dsimp [p]; linarith [z.proxy_error_upper hζ₀]))
      (by positivity)

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

theorem signed_physical_proxyR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    {a b M δ B θ ζ Λ : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ) (hζ : ζ ≤ z.massExp)
    (hM : 2 ≤ M) (he : Real.exp 1 ≤ M)
    (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hδmax : δ ≤ M*(h.P (j+1):ℝ)^(z.mu/100000-0.5))
    (hB : (h.P (j+1):ℝ)^z.sExp/M ≤ |B|) (hB' : |B| ≤ M*(h.P (j+1):ℝ)^z.sExp)
    (hθ : (h.P (j+1):ℝ)^(-z.widthExp-ζ)/M ≤ |θ|)
    (hcoarse :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc a b, ∀ y ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u y-B| ≤ |B|/2)
    (hδb :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc a b, |signedDifference θ (chordLog u δ) x| ≤ M*(h.P (j+1):ℝ)^(-z.betaExp))
    (hδdb :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc a b,
        |signedDifference θ (chordCurvature u δ) x| ≤ M*(h.P (j+1):ℝ)^(z.derivativeExp ζ)) :
    let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
    let G := signedProxy Λ δ B θ (physicalSlope u) (chordLog u δ)
    let scale := Λ*(|B|^3*|θ|)
    let V := Real.exp (-1)*(1/16)*scale
    let W := (4*Real.exp 1*M+Real.exp (-1)*(1/16))*scale
    (∀ x ∈ Icc a b, HasDerivAt G (deriv G x) x) ∧
      ((∀ x ∈ Icc a b, V ≤ deriv G x ∧ deriv G x ≤ W) ∨
        (∀ x ∈ Icc a b, -W ≤ deriv G x ∧ deriv G x ≤ -V)) := by
  let P := (h.P (j+1):ℝ)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let c := logCurvature u
  let b₀ := chordLog u δ
  let b₁ := chordCurvature u δ
  let G := signedProxy Λ δ B θ (physicalSlope u) b₀
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hM' : 0 < M := by linarith
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by norm_num))
  have hN' : (N:ℝ) ≤ P^(0.49999:ℝ) := Nat.floor_le (pow_pos_of_large hP _).le
  have hU := Relative.prefix_solutionR reg hw hf hN
  change Solution ω ((1/32:ℝ)/N) _ u at hU
  have hρ : 0 < (1/32:ℝ)/N := by positivity
  have hB₀ : B ≠ 0 := abs_pos.mp ((div_pos (pow_pos_of_large hP _) hM').trans_le hB)
  have hθ₀ : θ ≠ 0 := abs_pos.mp ((div_pos (pow_pos_of_large hP _) hM').trans_le hθ)
  have hK := (signed_curvature_lipschitzR h reg j hf hf₁ hN hN').1
  have hK' (x y : ℝ) : |c x-c y| ≤ M*P^(0.14:ℝ)*|x-y| := by
    exact (hK x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM₁ (pow_pos_of_large hP _).le) (abs_nonneg _))
  have hcb (x : ℝ) : |c x-b₀ x| ≤ M^2*P^(z.mu/100000-0.36) := by
    rw [abs_sub_comm (c x) (b₀ x)]
    change |chordLog u δ x-logCurvature u x| ≤ _
    refine (chordLog_approx hU hρ hδ hK' x).trans ?_
    calc
      _ ≤ (M*P^(0.14:ℝ))*(M*P^(z.mu/100000-0.5)) :=
        mul_le_mul_of_nonneg_left hδmax (by positivity)
      _ = M^2*P^(z.mu/100000-0.36) := by
        rw [show (M*P^(0.14:ℝ))*(M*P^(z.mu/100000-0.5)) =
            M^2*(P^(0.14:ℝ)*P^(z.mu/100000-0.5)) by ring,← Real.rpow_add hp]
        congr 1
        ring
  have hDb (x : ℝ) : |b₁ x| ≤ M*P^(0.14:ℝ) := by
    unfold b₁ chordCurvature
    rw [abs_div,abs_of_pos hδ,div_le_iff₀ hδ]
    have H := hK' (x+δ) x
    rwa [add_sub_cancel_left,abs_of_pos hδ] at H
  have hcNorm (x : ℝ) : |c x| ≤ M*P^(0.0484:ℝ) := by
    have H := (signed_curvature_boundsR h reg j hf hf₁ hN hN' x).1
    rw [physicalCurvatureJet_zero hU.deriv hρ.le] at H
    exact H.trans (mul_le_mul_of_nonneg_right hM₀ (pow_pos_of_large hP _).le)
  have hbNorm (x : ℝ) : |b₀ x| ≤ M*P^(0.0484:ℝ) := by
    exact signed_chord_mv hδ (fun y _ => logSlope_hasDeriv hU hρ y) (fun y _ => hcNorm y)
  have hnorm {e : ℝ} (hs : e+z.mu/100000-0.5 ≤ -(0.0001:ℝ))
      {v : ℝ} (hv : |v| ≤ M*P^e) : |δ*v| ≤ 1 := by
    have hMpow : M^2 ≤ P^(0.0001:ℝ) :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ M) (by norm_num : (2:ℕ) ≤ 10)).trans
        ((le_mul_of_one_le_left (pow_nonneg hM'.le 10) (by norm_num : (1:ℝ) ≤ 128)).trans hBig)
    rw [abs_mul,abs_of_pos hδ]
    refine (mul_le_mul hδmax hv (abs_nonneg _) (by positivity)).trans ?_
    rw [show (M*P^(z.mu/100000-0.5))*(M*P^e) =
      M^2*(P^(z.mu/100000-0.5)*P^e) by ring,← Real.rpow_add hp]
    refine (mul_le_mul hMpow (pow_order hP (show z.mu/100000-0.5+e ≤ -(0.0001:ℝ) by linarith only [hs])) (by positivity)
      (pow_pos_of_large hP _).le).trans_eq ?_
    rw [← Real.rpow_add hp,show (0.0001:ℝ)+(-0.0001)=0 by norm_num,Real.rpow_zero]
  have hmu := (Ledger.all_bounds hz).mu.2
  have hBn : |δ*B| ≤ 1 := hnorm (by linarith [((ledger_s_bounds hz).2)]) hB'
  have hbn (x : ℝ) : |δ*b₀ x| ≤ 1 := hnorm (by linarith) (hbNorm x)
  have pointwise (x : ℝ) (hx : x ∈ Icc a b) :
      ∃ D, HasDerivAt G D x ∧
        if 0 < B^3*θ then
          Λ*(Real.exp (-1)*((1/2:ℝ)/8))*(|B|^3*|θ|) ≤ D ∧
            D ≤ Λ*(4*Real.exp 1*M+Real.exp (-1)*((1/2:ℝ)/8))*(|B|^3*|θ|)
        else
          -Λ*(4*Real.exp 1*M+Real.exp (-1)*((1/2:ℝ)/8))*(|B|^3*|θ|) ≤ D ∧
            D ≤ -Λ*(Real.exp (-1)*((1/2:ℝ)/8))*(|B|^3*|θ|) := by
    let Ec := M*P^(-z.betaExp)+2*M^2*P^(z.mu/100000-0.36)
    have hEc : |signedDifference θ c x| ≤ Ec := by
      have H := abs_add_le (signedDifference θ b₀ x)
        ((c (x+θ)-b₀ (x+θ))-(c x-b₀ x))
      have he : signedDifference θ b₀ x+
          ((c (x+θ)-b₀ (x+θ))-(c x-b₀ x))=signedDifference θ c x := by unfold signedDifference; ring
      rw [he] at H
      exact H.trans ((add_le_add (hδb x hx) ((abs_sub _ _).trans
        (add_le_add (hcb (x+θ)) (hcb x)))).trans_eq (by dsimp [Ec]; ring))
    have herr := proxy_drift_budget hz hζ hP (by linarith) he hBig hB hB' hθ hδ.le hδmax
      (Ec := Ec) (Eb := M*P^(-z.betaExp)) (Ed := M*P^(z.derivativeExp ζ)) (Db := M*P^(0.14:ℝ))
      le_rfl (by positivity) le_rfl le_rfl (by positivity) le_rfl
    exact signed_proxy_drift_at hδ hΛ hB₀ hθ₀ (by norm_num)
      (physicalSlope_hasDeriv hU hρ) (chordLog_hasDeriv hU hρ δ)
      (fun y hy => ⟨⟨physicalSlope_ge hU hρ.le y,(physicalSlope_le_two hU hρ.le y).trans hM⟩,
        hcoarse x hx y hy⟩)
      hBn (hbn x) (hbn (x+θ)) hEc (hδb x hx) (hδdb x hx) (hDb x) herr
  refine ⟨fun x hx => ?_,?_⟩
  · obtain ⟨D,hD,_⟩ := pointwise x hx
    exact hD.deriv ▸ hD
  · by_cases hp : 0 < B^3*θ
    · left
      intro x hx
      obtain ⟨D,hD,hBD⟩ := pointwise x hx
      rw [if_pos hp] at hBD
      change _ ≤ deriv G x ∧ deriv G x ≤ _
      rw [hD.deriv]
      constructor <;> nlinarith only [hBD.1,hBD.2]
    · right
      intro x hx
      obtain ⟨D,hD,hBD⟩ := pointwise x hx
      rw [if_neg hp] at hBD
      change _ ≤ deriv G x ∧ deriv G x ≤ _
      rw [hD.deriv]
      constructor <;> nlinarith only [hBD.1,hBD.2]

end KAM.III

namespace KAM.III
open KAM.I

namespace ReadyPairs

variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

def physical_returns (j : ℕ) (x : Ledger.Point) (hx : Ledger.Domain x)
    (hlarge : 64 ≤ (h.P (j+1):ℝ)^(0.12:ℝ)) :
    PhysicalReturns ω (h.P (j+1)) (h.U (j+1)) (CF.num hw (h.index (j+1))) x := by
  let P := (h.P (j+1):ℝ)
  let U := h.U (j+1)
  let pU := CF.num hw (h.index (j+1))
  let S := P^(x.widthExp+x.massExp)
  let N := ⌊P^x.massExp⌋₊
  have hb := Ledger.signed_bounds hx
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hU : 0 < U := den_pos hw _
  have hwide : (0.12:ℝ) ≤ x.widthExp := by linarith [hb.density,hb.count_width]
  have hmass := hb.mass_pos
  have hS : 2 ≤ S := (show (2:ℝ) ≤ 64 by norm_num).trans (hlarge.trans
    (pow_order hP (show (0.12:ℝ) ≤ x.widthExp+x.massExp by linarith)))
  have hSp : 0 < S := by linarith
  have hP64 : 64 ≤ P := hlarge.trans (by
    simpa only [Real.rpow_one] using pow_order hP (by norm_num : (0.12:ℝ) ≤ 1))
  have hU' : S ≤ U := by
    have H := (h.U_square_comparisonR (j+1)).2
    have Hb : 2*S ≤ P^(0.5:ℝ) := by
      calc
        _ ≤ P^(0.12:ℝ)*S := mul_le_mul_of_nonneg_right (by linarith [hlarge]) hSp.le
        _ = P^(0.12+x.widthExp+x.massExp) := by
          dsimp [S]
          rw [← Real.rpow_add hp]
          congr 1
          ring
        _ ≤ _ := pow_order hP (by linarith [hb.return_density,hb.return_hi])
    change S ≤ (U:ℝ)
    change P^(0.5:ℝ) ≤ 2*(U:ℝ) at H
    linarith
  let a := h.nearOrbit_ledgerR j x hS hU'
  have he := h.grid_frequency_errorR (j+1)
  have he' : (4*P^x.returnExp)*(2*P^(-(1.5:ℝ))) ≤ 1/(8*S) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hSp)).2
    have heq : (4*P^x.returnExp)*(2*P^(-(1.5:ℝ)))*(8*S) =
        64*P^(x.returnExp-1.5+(x.widthExp+x.massExp)) := by
      dsimp [S]
      calc
        _ = 64*((P^x.returnExp*P^(-(1.5:ℝ)))*P^(x.widthExp+x.massExp)) := by ring
        _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; rfl
    rw [heq]
    have HT := pow_order hP (b := -1) (show x.returnExp-1.5+(x.widthExp+x.massExp) ≤ -1 by
      linarith [hb.return_density,hb.return_hi])
    refine (mul_le_mul_of_nonneg_left HT (by norm_num)).trans ?_
    rw [Real.rpow_neg_one]
    exact (mul_le_mul_of_nonneg_right hP64 (inv_nonneg.mpr hp.le)).trans_eq (mul_inv_cancel₀ hp.ne')
  have H := a.gridLabel_bounds hU pU hSp he he'
  have hN (i : ℕ) (hi : i < N) : |(a.gridLabel U pU i:ℝ)/U| ≤ 6*P^(-x.widthExp) := by
    have hb := Nat.floor_le (pow_pos_of_large hP x.massExp).le
    have hb₀ := H.1 i hi
    refine hb₀.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
      hSp.le).trans_eq ?_)
    dsimp [S]
    rw [mul_div_assoc,← Real.rpow_sub hp]
    congr 2
    ring
  have hinside : 6*P^(-x.widthExp) < 1/2 := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    apply (div_lt_iff₀ (pow_pos_of_large hP _)).2
    linarith [hlarge.trans (pow_order hP hwide)]
  have hL (i : ℕ) (hi : i < N) : |(a.lag i:ℝ)| ≤ 4*P^x.returnExp := a.lag_bound i hi
  have hlag (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) :
      |((a.lag i-a.lag j:ℤ):ℝ)| ≤ 8*P^x.returnExp := by
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans ((add_le_add (hL i hi) (hL j hj)).trans_eq (by ring))
  refine ⟨a,hN,hinside,H.2,?_,hlag⟩
  intro i hi k hk
  rw [a.gridLabel_real hU,a.gridLabel_real hU,Int.cast_sub,Int.cast_sub]
  have heq :
      (a.lag i:ℝ)*((pU:ℝ)/U)-a.winding i-((a.lag k:ℝ)*((pU:ℝ)/U)-a.winding k)-
        (((a.lag i:ℝ)-(a.lag k:ℝ))*ω-((a.winding i:ℝ)-(a.winding k:ℝ))) =
      ((a.lag i:ℝ)-(a.lag k:ℝ))*((pU:ℝ)/U-ω) := by ring
  dsimp only
  rw [heq,abs_mul]
  have hl := hlag i hi k hk
  rw [Int.cast_sub] at hl
  calc
    _ ≤ (8*P^x.returnExp)*(2*P^(-(1.5:ℝ))) :=
      mul_le_mul hl he (abs_nonneg _) (by positivity)
    _ = 16*(P^x.returnExp*P^(-(1.5:ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hp]; rfl

end ReadyPairs

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

theorem signed_chord_rotationR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hN₀ : 0 < N) (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {θ δ K₀ K₁ : ℝ} (hδ : 0 < δ) (ℓ k : ℤ)
    (hK₀ : ∀ x y,
      |(logCurvature (axisPrefix ω f H) x-logCurvature (axisPrefix ω f N) x)-
        (logCurvature (axisPrefix ω f H) y-logCurvature (axisPrefix ω f N) y)| ≤ K₀*|x-y|)
    (hK₁ : ∀ x y,
      |deriv (fun t => logCurvature (axisPrefix ω f H) t-logCurvature (axisPrefix ω f N) t) x-
        deriv (fun t => logCurvature (axisPrefix ω f H) t-logCurvature (axisPrefix ω f N) t) y| ≤ K₁*|x-y|)
    (x : ℝ) :
    let U := axisPrefix ω f H
    let V := axisPrefix ω f N
    let E (s : ℝ) (K : ℝ) := |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^s+
      K*|θ-((ℓ:ℝ)*ω-k)|
    |signedDifference θ (chordLog U δ) x-signedDifference θ (chordLog V δ) x| ≤ E (3-r) K₀ ∧
      |signedDifference θ (chordCurvature U δ) x-signedDifference θ (chordCurvature V δ) x| ≤ E (4-r) K₁ := by
  let U := axisPrefix ω f H
  let V := axisPrefix ω f N
  let F₀ := fun x => logSlope U x-logSlope V x
  let F₁ := fun x => logCurvature U x-logCurvature V x
  let F₂ := deriv F₁
  have hUρ : 0 < (1/32:ℝ)/H := by have := hN₀.trans_le hNH; positivity
  have hVρ : 0 < (1/32:ℝ)/N := by positivity
  have hU := (finite_prefix reg hw le_rfl (hN₀.trans_le hNH)
    ((Wiener.proj_norm _ _).trans hf) (proj_embed (le_refl H) f)).1
  have hV := (finite_prefix reg hw le_rfl hN₀
    ((Wiener.proj_norm _ _).trans hf) (proj_embed (le_refl N) f)).1
  have h₀ (x : ℝ) : HasDerivAt F₀ (F₁ x) x :=
    (logSlope_hasDeriv hU hUρ x).sub (logSlope_hasDeriv hV hVρ x)
  have hdiffU (x : ℝ) : DifferentiableAt ℝ (logCurvature U) x := by
    have H := physicalCurvatureJet_hasDeriv (u := U) (k := 0) hUρ hU.deriv
      ((by norm_num : (0:ℝ) < 1/2).trans_le (physicalSlope_ge hU hUρ.le x)) (by norm_num)
    have hE : physicalCurvatureJet U 0=logCurvature U :=
      funext (physicalCurvatureJet_zero hU.deriv hUρ.le)
    rw [← hE]
    exact H.differentiableAt
  have hdiffV (x : ℝ) : DifferentiableAt ℝ (logCurvature V) x := by
    have H := physicalCurvatureJet_hasDeriv (u := V) (k := 0) hVρ hV.deriv
      ((by norm_num : (0:ℝ) < 1/2).trans_le (physicalSlope_ge hV hVρ.le x)) (by norm_num)
    have hE : physicalCurvatureJet V 0=logCurvature V :=
      funext (physicalCurvatureJet_zero hV.deriv hVρ.le)
    rw [← hE]
    exact H.differentiableAt
  have h₁ (x : ℝ) : HasDerivAt F₁ (F₂ x) x :=
    ((hdiffU x).sub (hdiffV x)).hasDerivAt
  have hF₁ : Function.Periodic F₁ 1 := (signed_logCurvature_periodic U).sub (signed_logCurvature_periodic V)
  have hF₂ : Function.Periodic F₂ 1 := signed_deriv_periodic hF₁
  have hDer {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) (θ x : ℝ) :
      HasDerivAt (signedDifference θ g) (signedDifference θ g' x) x := by
    have H := ((hd (x+θ)).comp x ((hasDerivAt_id x).add_const θ)).sub (hd x)
    change HasDerivAt (signedDifference θ g) (g' (x+θ)*1-g' x) x at H
    simpa only [mul_one,signedDifference] using H
  have hR₀ (y : ℝ) : |signedDifference ((ℓ:ℝ)*ω) F₁ y| ≤
      |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^(3-r) :=
    (paper_rotation_physicalR h reg j hR hN hN₀ hH hNH hf hsmall ℓ y).1
  have hR₁ (y : ℝ) : |signedDifference ((ℓ:ℝ)*ω) F₂ y| ≤
      |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^(4-r) := by
    have H := (paper_rotation_physicalR h reg j hR hN hN₀ hH hNH hf hsmall ℓ y).2
    change |deriv (signedDifference ((ℓ:ℝ)*ω) F₁) y| ≤ _ at H
    rwa [(hDer h₁ ((ℓ:ℝ)*ω) y).deriv] at H
  have hB₀ := signed_chord_mv (x := x) hδ (fun t _ => hDer h₀ θ t)
    (fun t _ => shift_bound_from_rotation (k := k) hF₁ hK₀ hR₀ t)
  have hB₁ := signed_chord_mv (x := x) hδ (fun t _ => hDer h₁ θ t)
    (fun t _ => shift_bound_from_rotation (k := k) hF₂ hK₁ hR₁ t)
  have he₀ : signedDifference θ (chordLog U δ) x-signedDifference θ (chordLog V δ) x=
      (signedDifference θ F₀ (x+δ)-signedDifference θ F₀ x)/δ := by
    dsimp [signedDifference,chordLog,F₀]
    simp only [add_comm,add_left_comm]
    ring_nf
  have he₁ : signedDifference θ (chordCurvature U δ) x-signedDifference θ (chordCurvature V δ) x=
      (signedDifference θ F₁ (x+δ)-signedDifference θ F₁ x)/δ := by
    dsimp [signedDifference,chordCurvature,F₁]
    simp only [add_comm,add_left_comm]
    ring_nf
  change |signedDifference θ (chordLog U δ) x-signedDifference θ (chordLog V δ) x| ≤ _ ∧
    |signedDifference θ (chordCurvature U δ) x-signedDifference θ (chordCurvature V δ) x| ≤ _
  rw [he₀,he₁]
  exact ⟨hB₀,hB₁⟩

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

theorem physicalFine_pair_weightsR {ω C : ℝ} {hw : Irrational ω}
    (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {z : Ledger.Point} (hz : Ledger.Domain z)
    {ε δ ψ₁ ψ₂ θ : ℝ} (he : 0 < ε)
    (hδ : (h.U (j+1):ℝ)*δ/(h.P (j+1):ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hbig : 640 ≤ (h.P (j+1):ℝ)^(0.25:ℝ))
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {l r K : ℝ} (hlr : l ≤ r) (hK : 0 ≤ K) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0) (hχ₁ : ∀ v, |v| ≤ 1 → χ v = 1)
    (hχB : ∀ v, |χ v| ≤ 1)
    (hχLip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) :
    let P := (h.P (j+1):ℝ)
    let U := (h.U (j+1):ℝ)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let B := -(Real.log ψ₂-Real.log ψ₁)/δ
    let A := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ
    let w := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 2 θ
    let H := r-l+P^(-z.countExp)
    let V := fineProductVariationConstant K ε * H*P^z.chiExp*P^ε
    (∀ x, |A x| ≤ 1) ∧
      (∀ x, A x ≠ 0 → w x=1) ∧
      (∀ x, w x ≠ 0 → |chordLog u δ x-B| ≤ 64*P^(-z.betaExp)) ∧
      (∀ x, A x ≠ 0 → |signedDifference θ (chordLog u δ) x| ≤ 64*P^(-z.betaExp)) ∧
      (∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation A n v ≤ V) ∧
      (∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation w n v ≤ V) := by
  let P := (h.P (j+1):ℝ)
  let U := (h.U (j+1):ℝ)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let B := -(Real.log ψ₂-Real.log ψ₁)/δ
  let A₀ := fun w => physicalMask χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ w
  let A := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ
  let w := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 2 θ
  let H := r-l+P^(-z.countExp)
  let V := fineProductVariationConstant K ε * H*P^z.chiExp*P^ε
  have hp : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hp (by norm_num))
  have hu := Relative.prefix_solutionR reg hw hf hN
  change Solution ω ((1/32:ℝ)/N) _ u at hu
  have hρ : 0 ≤ (1/32:ℝ)/N := by positivity
  have hβ : 0 ≤ z.betaExp := by
    have H := (Ledger.all_bounds hz).beta.1
    unfold Ledger.Point.betaExp
    linarith
  have g := fine_geometry_of_cellR h j hz hδ hleft hright
  have ha0 (w : ℝ) (x : ℝ) : |A₀ w x| ≤ 1 := hχB _
  change (∀ x, |A x| ≤ 1) ∧ (∀ x, A x ≠ 0 → w x=1) ∧
    (∀ x, w x ≠ 0 → |chordLog u δ x-B| ≤ 64*P^(-z.betaExp)) ∧
    (∀ x, A x ≠ 0 → |signedDifference θ (chordLog u δ) x| ≤ 64*P^(-z.betaExp)) ∧
    (∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation A n v ≤ V) ∧
    (∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation w n v ≤ V)
  have hw₁ : 320*(1:ℝ) ≤ P^(0.25:ℝ) := (by norm_num : (320:ℝ)*1 ≤ 640).trans hbig
  have hw₂ : 320*(2:ℝ) ≤ P^(0.25:ℝ) := (by norm_num : (320:ℝ)*2 ≤ 640).trans hbig
  have hHit (w : ℝ) (hw : 1 ≤ w) (hw' : 320*w ≤ P^(0.25:ℝ)) (x : ℝ) (hx : A₀ w x ≠ 0) :
      |chordLog u δ x-B| ≤ 32*w*P^(-z.betaExp) :=
    physicalMask_hit hu hρ g hβ hw hw' hχ hx
  have hVar (w : ℝ) (hw : 1 ≤ w) (hw' : 320*w ≤ P^(0.25:ℝ)) :
      ∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) →
        partitionVariation (paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ w θ) n v ≤ V := by
    let J := variationBound K (max 1 (256*4*(2/(1/2)+4))) ε * P^ε * (1+P^z.chiExp*(r-l))
    have hA := (lem_paper_variationR h reg j hz he hδ hleft hright hw hw' hf hf₁ ht₀ hlr hK χ hχ hχLip 0).2.1
    have hB := (lem_paper_variationR h reg j hz he hδ hleft hright hw hw' hf hf₁ ht₀ hlr hK χ hχ hχLip θ).2.1
    have hCut : cutoffExponent (z.beta/100000) (z.mu/100000) = z.chiExp := fine_exponent_ledger z
    have hh₁ : ∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation (A₀ w) n v ≤ J := by
      simpa only [A₀,J,u,N,P,U,Ledger.Point.betaExp,add_zero,hCut] using hA
    have hh₂ : ∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) →
        partitionVariation (fun x => A₀ w (x+θ)) n v ≤ J := by
      simpa only [A₀,J,u,N,P,U,Ledger.Point.betaExp,hCut] using hB
    intro n v hv hs
    have H' := (product_variation hlr (ha0 w) (fun x => ha0 w (x+θ)) hh₁ hh₂).2 n v hv hs
    refine H'.trans ?_
    have hb := Ledger.signed_bounds hz
    have hThick : 1+P^z.chiExp*(r-l) ≤ H*P^z.chiExp := by
      have HH := thickness_scale (ell := r-l) hp (hb.count_taylor.trans hb.taylor_chi).le
      simpa only [mul_comm (r-l)] using HH
    let C₀ := variationBound K (max 1 (256*4*(2/(1/2)+4))) ε
    have hC₀ : 0 ≤ C₀ := by
      dsimp [C₀,variationBound]
      have := Slow.constant_pos 2
      have := Real.log_nonneg (le_max_left (1:ℝ) (256*4*(2/(1/2)+4)))
      have := Real.log_pos (by norm_num : (1:ℝ)<2)
      positivity
    calc
      J+J = 2*C₀*P^ε*(1+P^z.chiExp*(r-l)) := by dsimp [J,C₀]; ring
      _ ≤ 2*C₀*P^ε*(H*P^z.chiExp) := mul_le_mul_of_nonneg_left hThick (by positivity)
      _ = V := by dsimp [V,fineProductVariationConstant,C₀]; ring
  refine ⟨?_,?_,?_,?_,hVar 1 (by norm_num) hw₁,hVar 2 (by norm_num) hw₂⟩
  · intro x
    change |A₀ 1 x*A₀ 1 (x+θ)| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (ha0 1 x) (ha0 1 (x+θ)) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · intro x hx
    change A₀ 1 x*A₀ 1 (x+θ) ≠ 0 at hx
    change A₀ 2 x*A₀ 2 (x+θ)=1
    have h₁ : A₀ 2 x=1 := physicalMask_enlarged_one hχ hχ₁ (left_ne_zero_of_mul hx)
    have h₂ : A₀ 2 (x+θ)=1 := physicalMask_enlarged_one hχ hχ₁ (right_ne_zero_of_mul hx)
    rw [h₁,h₂,mul_one]
  · intro x hx
    change A₀ 2 x*A₀ 2 (x+θ) ≠ 0 at hx
    exact (hHit 2 (by norm_num) hw₂ x (left_ne_zero_of_mul hx)).trans_eq (by norm_num)
  · intro x hx
    change A₀ 1 x*A₀ 1 (x+θ) ≠ 0 at hx
    have H₀ := hHit 1 (by norm_num) hw₁ x (left_ne_zero_of_mul hx)
    have H₁ := hHit 1 (by norm_num) hw₁ (x+θ) (right_ne_zero_of_mul hx)
    unfold signedDifference
    have H := abs_sub (chordLog u δ (x+θ)-B) (chordLog u δ x-B)
    rw [sub_sub_sub_cancel_right] at H
    exact H.trans ((add_le_add H₁ H₀).trans_eq (by ring))

end KAM.III

namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set Polynomial

theorem signed_chord_taylorR {ω C : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hN₀ : 0 < N) (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {θ δ K₀ K₁ : ℝ} (hδ : 0 < δ) (ℓ k : ℤ)
    (hK₀ : ∀ x y,
      |(logCurvature (axisPrefix ω f H) x-logCurvature (axisPrefix ω f N) x)-
        (logCurvature (axisPrefix ω f H) y-logCurvature (axisPrefix ω f N) y)| ≤ K₀*|x-y|)
    (hK₁ : ∀ x y,
      |deriv (fun t => logCurvature (axisPrefix ω f H) t-logCurvature (axisPrefix ω f N) t) x-
        deriv (fun t => logCurvature (axisPrefix ω f H) t-logCurvature (axisPrefix ω f N) t) y| ≤ K₁*|x-y|)
    (degree : ℕ) (x₀ : ℝ) :
    let ρ := (1/32:ℝ)/N
    let U := axisPrefix ω f H
    let E (s K : ℝ) := |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^s+
      K*|θ-((ℓ:ℝ)*ω-k)|
    ∃ T : ℝ[X], T.natDegree ≤ degree ∧
      ∀ x, |x-x₀| ≤ ρ/4 →
        |signedDifference θ (chordLog U δ) x-T.eval x| ≤ E (3-r) K₀+(1/2:ℝ)^degree*(4/δ) ∧
        |signedDifference θ (chordCurvature U δ) x-T.derivative.eval x| ≤
          E (4-r) K₁+(4/ρ)*(1/2:ℝ)^degree*(4/δ) := by
  let V := axisPrefix ω f N
  let ρ := (1/32:ℝ)/N
  let g := rotatedChordSeries V δ θ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hv := (finite_prefix reg hw le_rfl hN₀ ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (le_refl N) f)).1
  obtain ⟨hm,hs,hv⟩ := rotatedChordSeries_spec hv hρ (Jet.unpack_real _ _).2 hδ θ
  refine ⟨localTaylor g x₀ (degree+1),localTaylor_degree _ _ _,?_⟩
  intro x hx
  obtain ⟨h₀,h₁⟩ := signed_chord_rotationR h reg j hR hN hN₀ hH hNH hf hsmall hδ ℓ k hK₀ hK₁ x
  obtain ⟨ht,ht'⟩ := localTaylor_C1 hm hρ hx degree
  rw [(hv x).1] at ht
  rw [(hv x).2] at ht'
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add h₀ (ht.trans (mul_le_mul_of_nonneg_left hs (by positivity)))),
    (abs_sub_le _ _ _).trans (add_le_add h₁ (ht'.trans (mul_le_mul_of_nonneg_left hs (by positivity))))⟩

end KAM.III
