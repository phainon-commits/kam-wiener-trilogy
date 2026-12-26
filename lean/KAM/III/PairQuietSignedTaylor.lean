import KAM.III.PairQuietFine
import KAM.III.SignedFinePhysical

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set Polynomial
theorem quiet_chord_taylor {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) {R : ℝ} {N H : ℕ}
    (hR : ((blocks j).P.curr:ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1)
    (hN₀ : 0 < N) (hH : (H:ℝ) ≤ ((blocks j).P.curr:ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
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
  obtain ⟨h₀,h₁⟩ := quiet_chord_rotation h reg j hquiet hR hN hN₀ hH hNH hf hsmall hδ ℓ k hK₀ hK₁ x
  obtain ⟨ht,ht'⟩ := localTaylor_C1 hm hρ hx degree
  rw [(hv x).1] at ht
  rw [(hv x).2] at ht'
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add h₀ (ht.trans (mul_le_mul_of_nonneg_left hs (by positivity)))),
    (abs_sub_le _ _ _).trans (add_le_add h₁ (ht'.trans (mul_le_mul_of_nonneg_left hs (by positivity))))⟩

theorem quiet_physical_taylor {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {δ θ d : ℝ} (hd : 0 < d) (hδ : d*((blocks j).P.curr:ℝ)^(-(0.5:ℝ)) ≤ δ)
    (ℓ k : ℤ) (hl : |(ℓ:ℝ)| ≤ 8*((blocks j).P.curr:ℝ)^z.returnExp)
    (hθ : |θ-((ℓ:ℝ)*ω-k)| ≤ 16*((blocks j).P.curr:ℝ)^(z.returnExp-1.5))
    (x₀ : ℝ) :
    let P := ((blocks j).P.curr:ℝ)
    let R := P^z.taylorExp
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    ∃ degree : ℕ, ∃ T : ℝ[X], T.natDegree ≤ degree ∧
      (degree:ℝ) ≤ 1+(Real.log (max 1 (4/d))+2*Real.log P)/Real.log 2 ∧
      ∀ x, |x-x₀| ≤ 1/(128*R) →
        |signedDifference θ (chordLog u δ) x-T.eval x| ≤ rotatedTaylorCost₀*P^(-z.betaExp) ∧
        |signedDifference θ (chordCurvature u δ) x-T.derivative.eval x| ≤
          rotatedTaylorCost₁*P^(z.taylorExp-z.betaExp) := by
  let P := ((blocks j).P.curr:ℝ)
  let R := P^z.taylorExp
  let N := ⌊R⌋₊
  let H := ⌊P^(0.49999:ℝ)⌋₊
  let ρ := (1/32:ℝ)/N
  let U := axisPrefix ω f H
  let V := axisPrefix ω f N
  let M := max 1 (4/d)
  have hb := Ledger.signed_bounds hz
  have hz' := Ledger.all_bounds hz
  have hP : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp := zero_lt_one.trans_le hP
  have hpR := pow_pos_of_large hP z.taylorExp
  have hβ : z.betaExp ≤ 0.549 := by unfold Ledger.Point.betaExp; linarith [hz'.beta.2]
  have hδp := hδ
  change d*P^(-(0.5:ℝ)) ≤ δ at hδp
  have hδ' : 0 < δ := (mul_pos hd (pow_pos_of_large hP _)).trans_le hδp
  have hR : P^(0.27:ℝ) ≤ R := pow_order hP hb.taylor_lo.le
  have hN₀ : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by linarith [hb.taylor_lo]))
  have hN : R ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one R).le
  have hNH : N ≤ H := Nat.floor_mono (pow_order hP (by linarith [hb.taylor_hi]))
  have hH₀ := hN₀.trans_le hNH
  have hH : (H:ℝ) ≤ P^(0.49999:ℝ) := Nat.floor_le (pow_pos_of_large hP _).le
  have hRN : (N:ℝ) ≤ R := Nat.floor_le hpR.le
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hUρ : 0 < (1/32:ℝ)/H := by positivity
  have hU := Relative.prefix_solution reg hw hf hH₀
  have hV := Relative.prefix_solution reg hw hf hN₀
  have hCU := quiet_curvature_lipschitz h reg j hquiet hf hf₁ hH₀ hH
  have hCV := quiet_curvature_lipschitz h reg j hquiet hf hf₁ hN₀ ((Nat.cast_le.mpr hNH).trans hH)
  have hL₀ (x y : ℝ) : |(logCurvature U x-logCurvature V x)-(logCurvature U y-logCurvature V y)| ≤
      (2*curvatureCost₁*P^(0.14:ℝ))*|x-y| := by
    rw [show (logCurvature U x-logCurvature V x)-(logCurvature U y-logCurvature V y)=
      (logCurvature U x-logCurvature U y)-(logCurvature V x-logCurvature V y) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hCU.1 x y) (hCV.1 x y)).trans_eq (by ring))
  have hL₁ (x y : ℝ) :
      |deriv (fun t => logCurvature U t-logCurvature V t) x-
        deriv (fun t => logCurvature U t-logCurvature V t) y| ≤
        (2*curvatureCost₂*P^(0.496:ℝ))*|x-y| := by
    have hd (t : ℝ) : deriv (fun t => logCurvature U t-logCurvature V t) t =
        deriv (logCurvature U) t-deriv (logCurvature V) t :=
      deriv_sub (physical_curvature_hasDeriv hU hUρ t).differentiableAt
        (physical_curvature_hasDeriv hV hρ t).differentiableAt
    rw [hd,hd,show deriv (logCurvature U) x-deriv (logCurvature V) x-
        (deriv (logCurvature U) y-deriv (logCurvature V) y) =
      (deriv (logCurvature U) x-deriv (logCurvature U) y)-
        (deriv (logCurvature V) x-deriv (logCurvature V) y) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hCU.2 x y) (hCV.2 x y)).trans_eq (by ring))
  obtain ⟨degree,hdeg,hdeg'⟩ := exists_logarithmic_degree hP (le_max_left 1 (4/d))
    (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨T,hT,hApprox⟩ := quiet_chord_taylor h reg j hquiet hR hN hN₀ hH hNH hf hsmall hδ' ℓ k hL₀ hL₁ degree x₀
  refine ⟨degree,T,hT,hdeg',?_⟩
  intro x hx
  have hwidth : 1/(128*R) ≤ ρ/4 := by
    dsimp [ρ]
    rw [div_div]
    have he : (1 / 32:ℝ) / ((N:ℝ)*4)=1/(128*(N:ℝ)) := by ring
    rw [he]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hRN (by norm_num))
  obtain ⟨h₀,h₁⟩ := hApprox x (hx.trans hwidth)
  have hC₀ : 0 ≤ curvatureCost₁ := by
    have := Slow.constant_pos 2
    have := Slow.constant_pos 3
    unfold curvatureCost₁
    positivity
  have hC₁ : 0 ≤ curvatureCost₂ := by
    have := Slow.constant_pos 2
    have := Slow.constant_pos 3
    have := Slow.constant_pos 4
    unfold curvatureCost₂
    positivity
  have hF₀ : 0 ≤ rotationHighConstant := by
    have hL : 0 ≤ slowInverseConstant := by
      unfold slowInverseConstant
      have H := prefixSingleFactor_pos (show (0:ℝ) ≤ 100002 by norm_num) (show (0:ℝ) < 1/128 by norm_num)
      positivity
    unfold rotationHighConstant rotationSourceConstant rotationVelocityConstant rotationEdgeConstant
      rotationCurvatureConstant scaledCurvatureBound
    positivity
  have hPow₀ : z.returnExp+z.taylorExp*(3-r) = -z.betaExp := by
    norm_num [r]
    linarith [z.taylor_balance]
  have hPow₁ : z.returnExp+z.taylorExp*(4-r) = z.taylorExp-z.betaExp := by
    norm_num [r]
    linarith [z.taylor_balance]
  have hLag (s e : ℝ) (he : z.returnExp+z.taylorExp*s=e) :
      |(ℓ:ℝ)| *rotationHighConstant*‖f‖*R^s ≤ 8*rotationHighConstant*P^e := by
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hl hF₀) hf₁ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (pow_pos_of_large hP _).le) hF₀))
      (Real.rpow_pos_of_pos hpR s).le
    refine H.trans_eq ?_
    rw [← Real.rpow_mul hp.le,mul_one,show 8*P^z.returnExp*rotationHighConstant*P^(z.taylorExp*s) =
      8*rotationHighConstant*(P^z.returnExp*P^(z.taylorExp*s)) by ring,← Real.rpow_add hp,he]
  have hAngle (b K e : ℝ) (hK : 0 ≤ K) (he : b+(z.returnExp-1.5) ≤ e) :
      (2*K*P^b)*|θ-((ℓ:ℝ)*ω-k)| ≤ 32*K*P^e := by
    calc
      _ ≤ (2*K*P^b)*(16*P^(z.returnExp-1.5)) :=
        mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = 32*K*P^(b+(z.returnExp-1.5)) := by
        rw [show (2*K*P^b)*(16*P^(z.returnExp-1.5))=32*K*(P^b*P^(z.returnExp-1.5)) by ring,
          ← Real.rpow_add hp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_order hP he) (by positivity)
  have hδi : 4/δ ≤ M*P^(0.5:ℝ) := by
    calc
      _ ≤ 4/(d*P^(-(0.5:ℝ))) := div_le_div_of_nonneg_left (by norm_num)
        (mul_pos hd (pow_pos_of_large hP _)) hδp
      _ = (4/d)*P^(0.5:ℝ) := by
        rw [Real.rpow_neg hp.le]
        field_simp [hd.ne',(pow_pos_of_large hP (0.5:ℝ)).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos_of_large hP _).le
  have hGeom : (1/2:ℝ)^degree*(4/δ) ≤ P^(-z.betaExp) := by
    have HP := Real.rpow_pos_of_pos hp (2:ℝ)
    have hGeo : (1/2:ℝ)^degree*(M*P^(2:ℝ)) ≤ 1 := by
      simpa only [Real.rpow_two] using hdeg
    refine (mul_le_mul_of_nonneg_left hδi (by positivity)).trans ?_
    have H := mul_le_mul_of_nonneg_right hGeo (pow_pos_of_large hP (-(1.5:ℝ))).le
    have heq : (1/2:ℝ)^degree*(M*P^(2:ℝ))*P^(-(1.5:ℝ)) =
         (1/2:ℝ)^degree*(M*P^(0.5:ℝ)) := by
      rw [mul_assoc,mul_assoc M,← Real.rpow_add hp]
      norm_num
    rw [heq,one_mul] at H
    exact H.trans (pow_order hP (by linarith))
  have hGeom' : (4/ρ)*(1/2:ℝ)^degree*(4/δ) ≤ 128*P^(z.taylorExp-z.betaExp) := by
    have hρN : 4/ρ = 128*(N:ℝ) := by dsimp [ρ]; field_simp [Nat.cast_ne_zero.mpr hN₀.ne']; ring
    rw [mul_assoc,hρN]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hRN (by norm_num)) hGeom (by positivity)
      (by positivity)).trans_eq ?_
    dsimp [R]
    rw [mul_assoc,← Real.rpow_add hp]
    congr 2
  have HH₀ := hLag (3-r) (-z.betaExp) hPow₀
  have HH₁ := hLag (4-r) (z.taylorExp-z.betaExp) hPow₁
  have HA₀ := hAngle 0.14 curvatureCost₁ (-z.betaExp) hC₀ (by linarith [hb.angle_zero])
  have HA₁ := hAngle 0.496 curvatureCost₂ (z.taylorExp-z.betaExp) hC₁ (by linarith [hb.angle_one])
  exact ⟨h₀.trans ((add_le_add (add_le_add HH₀ HA₀) hGeom).trans_eq (by unfold rotatedTaylorCost₀; ring)),
    h₁.trans ((add_le_add (add_le_add HH₁ HA₁) hGeom').trans_eq (by unfold rotatedTaylorCost₁; ring))⟩

theorem quiet_phase_error_budget {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) {z : Ledger.Point} (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    {M δ θ B Λ x ζ : ℝ} (hM : 2 ≤ M) (he : Real.exp 1 ≤ M) (hδ : 0 < δ) (hΛ : 0 < Λ)
    (hζ₀ : 0 ≤ ζ) (hM₀ : curvatureCost₀ ≤ M)
    (hBig : 128*M^10 ≤ ((blocks j).P.curr:ℝ)^(0.0001:ℝ))
    (hδmax : δ ≤ M*((blocks j).P.curr:ℝ)^(z.mu/100000-0.5))
    (hB₀ : B ≠ 0) (hB : |B| ≤ M*((blocks j).P.curr:ℝ)^z.sExp)
    (hθ₀ : θ ≠ 0) (hθ : |θ| ≤ M*((blocks j).P.curr:ℝ)^(-z.widthExp-ζ))
    (hΛ' : Λ ≤ M*((blocks j).P.curr:ℝ)^z.hiExp)
    (hcoarse :
      let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
      ∀ t ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u t-B| ≤ |B|/2)
    (hFine :
      let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
      |chordLog u δ x-B| ≤ M*((blocks j).P.curr:ℝ)^(-z.betaExp)) :
    let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
    |Λ*signedDifference θ (physicalSlope u) x*(chordExp δ (chordLog u δ x)-chordExp δ B)| ≤
      (4*M^5)*((blocks j).P.curr:ℝ)^(-2*z.shiftExp-0.00035) := by
  let P := ((blocks j).P.curr:ℝ)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let c := logCurvature u
  let A := physicalSlope u
  let b := chordLog u δ
  have hP : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp := zero_lt_one.trans_le hP
  have hMp : 0 < M := by linarith
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by norm_num))
  have hN' : (N:ℝ) ≤ P^(0.49999:ℝ) := Nat.floor_le (pow_pos_of_large hP _).le
  have hU := Relative.prefix_solution reg hw hf hN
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
    have H := (quiet_curvature_bounds h reg j hquiet hf hf₁ hN hN' y).1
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

end KAM.III.History
