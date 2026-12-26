import KAM.III.PairQuietSignedTaylor
import KAM.III.SignedFinePhysical

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set Polynomial
set_option maxHeartbeats 600000 in
theorem quiet_signed_pair {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {l r X₀ M δ B θ L : ℝ} {d : ℕ} {i₀ i₁ : ℤ} {A w : ℝ → ℝ}
    (hlr : l ≤ r) (hD : 1 ≤ d) (hD' : d < ⌊((blocks j).P.curr:ℝ)^z.massExp⌋₊)
    (hM : 2 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ ((blocks j).P.curr:ℝ)^(0.0001:ℝ))
    (hδmin : 1/2*((blocks j).P.curr:ℝ)^(-(0.5:ℝ)) ≤ δ)
    (hδmax : δ ≤ M*((blocks j).P.curr:ℝ)^(z.mu/100000-0.5))
    (hB : ((blocks j).P.curr:ℝ)^z.sExp/M ≤ |B|) (hB' : |B| ≤ M*((blocks j).P.curr:ℝ)^z.sExp)
    (hθ : ((d:ℝ)/((blocks j).P.curr:ℝ)^(z.widthExp+z.massExp))/M ≤ |θ|)
    (hθ' : |θ| ≤ M*((d:ℝ)/((blocks j).P.curr:ℝ)^(z.widthExp+z.massExp)))
    (hΛ : ((blocks j).P.curr:ℝ)^z.loExp/M ≤ L*δ/((blocks j).U.curr:ℝ))
    (hΛ' : L*δ/((blocks j).U.curr:ℝ) ≤ M*((blocks j).P.curr:ℝ)^z.hiExp)
    (ℓ k : ℤ) (hl : |(ℓ:ℝ)| ≤ 8*((blocks j).P.curr:ℝ)^z.returnExp)
    (hangle : |θ-((ℓ:ℝ)*ω-k)| ≤ 16*((blocks j).P.curr:ℝ)^(z.returnExp-1.5))
    (hgrid : ∀ i ∈ Finset.Icc i₀ i₁, (i:ℝ)/((blocks j).U.curr:ℝ)+X₀ ∈ Icc l r)
    (hA : ∀ t ∈ Icc l r, |A t| ≤ 1)
    (hOne : ∀ x ∈ Icc l r, A x ≠ 0 → w x=1)
    (hcoarse : let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc l r, ∀ y ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u y-B| ≤ |B|/2)
    (hFine : let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc l r, w x ≠ 0 → |chordLog u δ x-B| ≤ M*((blocks j).P.curr:ℝ)^(-z.betaExp))
    (hFinePair : let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc l r, A x ≠ 0 →
        |signedDifference θ (chordLog u δ) x| ≤ (M/8)*((blocks j).P.curr:ℝ)^(-z.betaExp))
    {Av Wv : ℝ} (hAv : 0 ≤ Av) (hWv : 0 ≤ Wv)
    (hVa : ∀ (n : ℕ) (v : ℕ → ℝ), Monotone v → (∀ t, v t ∈ Icc l r) →
      partitionVariation A n v ≤ Av)
    (hVw : ∀ (n : ℕ) (v : ℕ → ℝ), Monotone v → (∀ t, v t ∈ Icc l r) →
      partitionVariation w n v ≤ Wv)
    (hVar :
      let P := ((blocks j).P.curr:ℝ)
      Av+2*Wv ≤ M*(r-l+P^(-z.countExp))*P^z.chiExp*P^(0.00001:ℝ)) :
    let P := ((blocks j).P.curr:ℝ)
    let U := ((blocks j).U.curr:ℝ)
    let H := r-l+P^(-z.countExp)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let phase := fun n : ℝ => signedDifference θ (signedPhase L δ (Shell.realLift u) (Shell.realLift u))
      (n/U+X₀)
    ‖∑ n ∈ Finset.Icc i₀ i₁, (A ((n:ℝ)/U+X₀):ℂ)*signedWave (phase n)‖/U ≤
      signedPairConstant M*H*P^(0.00001:ℝ)/(d:ℝ) := by
  classical
  let P := ((blocks j).P.curr:ℝ)
  let U := ((blocks j).U.curr:ℝ)
  let H := r-l+P^(-z.countExp)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let R := P^z.taylorExp
  let η := P^(-z.betaExp)
  let Λ := L*δ/U
  let C := signedPairBudgetConstant M
  let F := fun n : ℝ => signedDifference θ (signedPhase L δ (Shell.realLift u) (Shell.realLift u)) (n/U+X₀)
  let G := signedProxy Λ δ B θ (physicalSlope u) (chordLog u δ)
  let V := proxyLowerSpeed Λ B θ
  let W := proxyUpperSpeed Λ B θ M
  let E := (4*M^5)*P^(-2*z.shiftExp-0.00035)
  let e := KAM.II.Packet.unitSlope*(E+W/U)
  let grid := fun n : ℤ => (n:ℝ)/U+X₀
  let a := fun n : ℤ => (A (grid n):ℂ)*signedWave (F n)
  let width := 128*R
  let T := M/2*η
  let D := M/2*η*R*(d:ℝ)
  let E₀ := rotatedTaylorCost₀*η
  let E₁ := rotatedTaylorCost₁*P^(z.taylorExp-z.betaExp)
  let degree := ⌊1+(Real.log 8+2*Real.log P)/Real.log 2⌋₊
  have hP : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp := zero_lt_one.trans_le hP
  have hU : 0 < U := Nat.cast_pos.mpr ((blocks j).U_valid.1.trans_le (blocks j).U_valid.2)
  have hmesh := (show ((blocks j).P.curr:ℝ)^(0.5:ℝ) ≤ 2*((blocks j).U.curr:ℝ) from by simpa only [show (0.5:ℝ)=1/2 by norm_num] using (blocks j).half_scale)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hM' : 0 < M := by linarith
  have hη : 0 < η := pow_pos_of_large hP _
  have hR : 0 < R := pow_pos_of_large hP _
  have hwidth : 0 < width := by dsimp [width]; positivity
  have hδ : 0 < δ := (mul_pos (by norm_num) (pow_pos_of_large hP _)).trans_le hδmin
  have hΛ₀ : 0 < Λ := (div_pos (pow_pos_of_large hP _) hM').trans_le hΛ
  have hB₀ : B ≠ 0 := abs_pos.mp ((div_pos (pow_pos_of_large hP _) hM').trans_le hB)
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by norm_num))
  have hu := Relative.prefix_solution reg hw hf hN
  change Solution ω ((1/32:ℝ)/N) _ u at hu
  have hρ : 0 < (1/32:ℝ)/N := by positivity
  have hm := (Ledger.signed_bounds hz).mass_pos.le
  have hDreal : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hD
  have hdP : (d:ℝ) ≤ P^z.massExp := (Nat.cast_le.mpr hD'.le).trans (Nat.floor_le (pow_pos_of_large hP _).le)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hDer : 0 < D := by dsimp [D]; positivity
  have hpart (t : ℝ) :
      ∃ poly : Polynomial ℝ, poly.natDegree ≤ degree ∧
        ∀ x, |x-t| ≤ 1/width →
          |signedDifference θ (chordLog u δ) x-poly.eval x| ≤ E₀ ∧
          |signedDifference θ (chordCurvature u δ) x-poly.derivative.eval x| ≤ E₁ := by
    obtain ⟨n,poly,hnd,hn,ht⟩ := quiet_physical_taylor h reg j hquiet z hz hf hf₁ hsmall
      (show (0:ℝ)<1/2 by norm_num) hδmin ℓ k hl hangle t
    have hn' : (n:ℝ) ≤ 1+(Real.log 8+2*Real.log P)/Real.log 2 := by
      norm_num at hn ⊢
      exact hn
    exact ⟨poly,hnd.trans (Nat.le_floor hn'),ht⟩
  let poly (i : ℤ) := Classical.choose (hpart (l+(i:ℝ)/width))
  have hpdeg (i : ℤ) : (poly i).natDegree ≤ degree := (Classical.choose_spec (hpart _)).1
  have hpap (i : ℤ) (x : ℝ) (hx : x ∈ Icc (l+(i:ℝ)/width) (l+((i:ℝ)+1)/width)) :
      |signedDifference θ (chordLog u δ) x-(poly i).eval x| ≤ E₀ ∧
      |signedDifference θ (chordCurvature u δ) x-(poly i).derivative.eval x| ≤ E₁ := by
    apply (Classical.choose_spec (hpart _)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),sub_le_iff_le_add]
    exact hx.2.trans_eq (by ring)
  have hZero (k i : ℤ) (hi : i ∈ Finset.Icc i₀ i₁)
      (hx : grid i ∈ Icc (l+(k:ℝ)/width) (l+((k:ℝ)+1)/width))
      (hpop : T ≤ |(poly k).eval (grid i)|) : a i=0 := by
    by_cases hb : A (grid i)=0
    · simp [a,hb]
    have H := hFinePair (grid i) (hgrid i hi) hb
    have H' := (hpap k (grid i) hx).1
    have hp : |(poly k).eval (grid i)| ≤ (M/8)*η+E₀ := by
      have H₀ := abs_sub_le ((poly k).eval (grid i))
        (signedDifference θ (chordLog u δ) (grid i)) 0
      rw [sub_zero,sub_zero,abs_sub_comm ((poly k).eval (grid i))] at H₀
      exact H₀.trans ((add_le_add H' H).trans_eq (add_comm _ _))
    have H₀ : E₀ ≤ (M/8)*η := mul_le_mul_of_nonneg_right hT₀ hη.le
    dsimp [T] at hpop
    have H₁ : 0 < M*η := mul_pos hM' hη
    exfalso
    nlinarith only [H₀,H₁,hp,hpop]
  let S := taylorGridSplit grid a (signedDifference θ (chordLog u δ))
    (signedDifference θ (chordCurvature u δ)) poly degree hlr hwidth hT hDer
    (fun i j hij => add_lt_add_left ((div_lt_div_iff_of_pos_right hU).2 (Int.cast_lt.mpr hij)) _)
    hgrid hpdeg hpap
    (fun i hi => by dsimp only [a]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖signedWave (F i)‖=1 from wave_real _ _,mul_one]; exact hA _ (hgrid i hi))
    hZero
  obtain ⟨ζ,hζ₀,hζ,hdEq,hθEq,hDerEq⟩ := ledger_distance_scale (show 1 < P by
    by_contra! H
    have He : P=1 := le_antisymm H hP
    change 128*M^10 ≤ P^(0.0001:ℝ) at hBig
    rw [He,Real.one_rpow] at hBig
    have HH := one_le_pow₀ (show 1 ≤ M by linarith) (n := 10)
    linarith) z hD hD'
  have hθlo : P^(-z.widthExp-ζ)/M ≤ |θ| := by rwa [← hθEq]
  have hθhi : |θ| ≤ M*P^(-z.widthExp-ζ) := by rwa [← hθEq]
  have hθ₀ : θ ≠ 0 := abs_pos.mp ((div_pos (pow_pos_of_large hP _) hM').trans_le hθlo)
  have hS := physical_phase_proxy_speed_budgets hz hζ₀ hζ hP hU hmesh hM he hΛ hΛ'
    hB hB' hθlo hθhi
  obtain ⟨hV,hW,hVS,hWS,hWUS⟩ := hS
  have hE : 0 ≤ E := by unfold E; positivity
  have hGs (q : ℤ×ℕ) (hq : q ∈ S.pieces) :
      let a := grid (S.lo q)
      let b := grid (S.hi q)
      (∀ x ∈ Icc a b, HasDerivAt G (deriv G x) x) ∧
        ((∀ x ∈ Icc a b, V ≤ deriv G x ∧ deriv G x ≤ W) ∨
          (∀ x ∈ Icc a b, -W ≤ deriv G x ∧ deriv G x ≤ -V)) := by
    have hs : Icc (grid (S.lo q)) (grid (S.hi q)) ⊆ Icc l r :=
      Icc_subset_Icc (S.bounds q hq).1 (S.bounds q hq).2
    refine quiet_physical_proxy h reg j hquiet z hz hf hf₁
      (a := grid (S.lo q)) (b := grid (S.hi q)) (θ := θ) (B := B) (Λ := Λ)
      hΛ₀ hδ hζ hM he hM₀ hM₁ hBig hδmax hB hB' hθlo
      (fun x hx y hy => hcoarse x (hs hx) y hy) ?_ ?_
    · dsimp only
      intro x hx
      refine (S.value q hq x hx).trans ?_
      dsimp [T,E₀,η]
      nlinarith only [mul_le_mul_of_nonneg_right hT₀ hη.le,show 0 ≤ M*η by positivity]
    · dsimp only
      intro x hx
      have Hlocal := S.derivative q hq x hx
      change |signedDifference θ (chordCurvature u δ) x| ≤ D+E₁ at Hlocal
      refine Hlocal.trans ?_
      have hpow : P^(z.taylorExp-z.betaExp) ≤ P^(z.derivativeExp ζ) := by
        rw [← hDerEq]
        exact le_mul_of_one_le_right (pow_pos_of_large hP _).le hDreal
      have heq : D=(M/2)*P^(z.derivativeExp ζ) := by
        dsimp [D,R,η]
        rw [show M/2*P^(-z.betaExp)*P^z.taylorExp*(d:ℝ) =
          M/2*((P^z.taylorExp*P^(-z.betaExp))*(d:ℝ)) by ring,
          ← Real.rpow_add hp,← sub_eq_add_neg,hDerEq]
      have he₁ : E₁ ≤ (M/2)*P^(z.derivativeExp ζ) :=
        mul_le_mul (hT₁.trans (by linarith : M/8 ≤ M/2)) hpow
          (pow_pos_of_large hP _).le (by positivity)
      rw [heq]
      calc
        (M/2)*P^(z.derivativeExp ζ)+E₁ ≤ (M/2)*P^(z.derivativeExp ζ)+(M/2)*P^(z.derivativeExp ζ) :=
          add_le_add le_rfl he₁
        _ = M*P^(z.derivativeExp ζ) := by ring
  let dF := fun t => G (t/U+X₀)+Λ*signedDifference θ (physicalSlope u) (t/U+X₀)*
    (chordExp δ (chordLog u δ (t/U+X₀))-chordExp δ B)
  have hF (t : ℝ) : HasDerivAt F (dF t) t := physical_phase_deriv hu hρ hU hδ
  have hΦ (t : ℝ) (ht : t/U+X₀ ∈ Icc l r) (hw : w (t/U+X₀) ≠ 0) :
      |dF t-G (t/U+X₀)| ≤ E := by
    dsimp only [dF]
    rw [add_sub_cancel_left]
    exact quiet_phase_error_budget h reg j hquiet hz hf hf₁ hM he hδ hΛ₀ hζ₀ hM₀ hBig hδmax
      hB₀ hB' hθ₀ hθhi hΛ' (hcoarse _ ht) (hFine _ ht hw)
  have hAsm := signed_assemble F dF G (deriv G) A w hlr hU hV hW hP hm hE
    hAv hWv hA hOne hF hVa hVw S hGs hΦ
  have hCLog : 0 ≤ signedDegreeConstant := by
    unfold signedDegreeConstant
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    positivity
  have hCS : 32*M^8 ≤ C := by
    unfold C signedPairBudgetConstant
    have H : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
    nlinarith only [mul_nonneg H (pow_nonneg hM'.le 8),hCLog,hM]
  have hC₁ : 1 ≤ C := (show 1 ≤ 32*M^8 by nlinarith [one_le_pow₀ (by linarith : (1:ℝ)≤M) (n := 8)]).trans hCS
  have hTH := thickness_scale (ell := r-l) hP (Ledger.signed_bounds hz).count_taylor.le
  have hDg : 4*(degree:ℝ)+1 ≤ signedDegreeConstant*P^(0.00001:ℝ) := by
    have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hlog8 := Real.log_nonneg (by norm_num : (1:ℝ)≤8)
    have hlogP := Real.log_nonneg hP
    exact signed_degree_bound hP (Nat.floor_le (by positivity))
  have hCount : ((r-l)*width+2)*(4*(degree:ℝ)+1) ≤ C*H*R*P^(0.00001:ℝ) := by
    have hW' : (r-l)*width+2 ≤ 130*H*R := by
      dsimp [width]
      change 1+(r-l)*R ≤ H*R at hTH
      have H' := mul_nonneg (sub_nonneg.mpr hlr) hR.le
      nlinarith only [hTH,H']
    have hCD : 130*signedDegreeConstant ≤ C := by
      unfold C signedPairBudgetConstant
      have H : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
      nlinarith only [mul_nonneg (pow_nonneg hM'.le 8) (show 0 ≤ 1+2*KAM.II.Packet.unitSlope by linarith),hM]
    calc
      _ ≤ (130*H*R)*(signedDegreeConstant*P^(0.00001:ℝ)) := mul_le_mul hW' hDg (by positivity) (by positivity)
      _ = (130*signedDegreeConstant)*(H*R*P^(0.00001:ℝ)) := by ring
      _ ≤ C*(H*R*P^(0.00001:ℝ)) := mul_le_mul_of_nonneg_right hCD (by positivity)
      _ = _ := by ring
  have hE' : e ≤ C*P^(-z.massExp-0.00025) := by
    have hEC : 4*M^5 ≤ 32*M^8 := by
      nlinarith only [pow_le_pow_right₀ (by linarith : (1:ℝ)≤M) (by norm_num : (5:ℕ)≤8),
        pow_nonneg hM'.le 5]
    have H := ledger_step_budget hP (show 0 ≤ 32*M^8 by positivity) hz hWUS
      (mul_le_mul_of_nonneg_right hEC (pow_pos_of_large hP _).le)
    have hunit : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
    refine (mul_le_mul_of_nonneg_left H hunit).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_pos_of_large hP _).le
    unfold C signedPairBudgetConstant
    nlinarith only [pow_nonneg hM'.le 8,hCLog,hM]
  have hMC : M ≤ C := by
    unfold C signedPairBudgetConstant
    have H : 0 ≤ KAM.II.Packet.unitSlope := by unfold KAM.II.Packet.unitSlope; positivity
    nlinarith only [show 0 ≤ 32*M^8*(1+2*KAM.II.Packet.unitSlope) by positivity,hCLog]
  have hvar : Av+2*Wv ≤ C*H*P^z.chiExp*P^(0.00001:ℝ) :=
    hVar.trans (by gcongr)
  have hTotal := signed_total_budget hP hz hC₁ hU
    ((div_le_div_of_nonneg_left (pow_pos_of_large hP _).le (by positivity) hCS).trans hVS)
    hW (hWS.trans (mul_le_mul_of_nonneg_right hCS hV.le))
    (hWUS.trans (mul_le_mul_of_nonneg_right hCS (pow_pos_of_large hP _).le))
    hmesh (show 0 ≤ e by unfold e KAM.II.Packet.unitSlope; positivity) hE'
    (sub_nonneg.mpr hlr) (le_add_of_nonneg_right (pow_pos_of_large hP _).le)
    (Nat.cast_nonneg (α := ℝ) S.pieces.card) (S.card_bound.trans hCount) hvar
  have hDiscard := signed_discard_budget hP hz hU hmesh hH hDreal hdP hM
    (R := R) (η := η) (T := T) (D := D) rfl hη rfl rfl hCount (by positivity)
  refine hAsm.trans ((add_le_add hTotal hDiscard).trans ?_)
  have heps : P^(-z.massExp) ≤ 1/(d:ℝ) := by
    rw [Real.rpow_neg hp.le,one_div]
    exact inv_anti₀ (by positivity) hdP
  have hLog : 0 ≤ signedLogConstant := by
    unfold signedLogConstant
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  refine (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left heps (show 0 ≤ (35+3*signedLogConstant)*C^3*H by positivity))
    (pow_pos_of_large hP (0.00001:ℝ)).le) _).trans_eq ?_
  unfold signedPairConstant
  dsimp [C]
  ring

set_option maxHeartbeats 600000 in
theorem quiet_pair_weights {ω C : ℝ} {hw : Irrational ω}
    (h : Realization hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) {z : Ledger.Point} (hz : Ledger.Domain z)
    {ε δ ψ₁ ψ₂ θ : ℝ} (he : 0 < ε)
    (hδ : ((blocks j).U.curr:ℝ)*δ/((blocks j).P.curr:ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hbig : 640 ≤ ((blocks j).P.curr:ℝ)^(0.25:ℝ))
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {l r K : ℝ} (hlr : l ≤ r) (hK : 0 ≤ K) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0) (hχ₁ : ∀ v, |v| ≤ 1 → χ v = 1)
    (hχB : ∀ v, |χ v| ≤ 1)
    (hχLip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) :
    let P := ((blocks j).P.curr:ℝ)
    let U := ((blocks j).U.curr:ℝ)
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
  let P := ((blocks j).P.curr:ℝ)
  let U := ((blocks j).U.curr:ℝ)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let B := -(Real.log ψ₂-Real.log ψ₁)/δ
  let A₀ := fun w => physicalMask χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ w
  let A := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ
  let w := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 2 θ
  let H := r-l+P^(-z.countExp)
  let V := fineProductVariationConstant K ε * H*P^z.chiExp*P^ε
  have hp : 1 ≤ P := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hp (by norm_num))
  have hu := Relative.prefix_solution reg hw hf hN
  change Solution ω ((1/32:ℝ)/N) _ u at hu
  have hρ : 0 ≤ (1/32:ℝ)/N := by positivity
  have hβ : 0 ≤ z.betaExp := by
    have H := (Ledger.all_bounds hz).beta.1
    unfold Ledger.Point.betaExp
    linarith
  have g := quiet_geometry_of_cell h j hz hδ hleft hright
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
    have hA := (quiet_fine_ordered h reg j hquiet hz he hδ hleft hright hw hw' hf hf₁ ht₀ hlr hK χ hχ hχLip 0).2.1
    have hB := (quiet_fine_ordered h reg j hquiet hz he hδ hleft hright hw hw' hf hf₁ ht₀ hlr hK χ hχ hχLip θ).2.1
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
theorem quiet_signed_fine_pair {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (hquiet : (blocks j).loud=false) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {l r X₀ M δ θ L K ψ₁ ψ₂ : ℝ} {d : ℕ} {i₀ i₁ : ℤ}
    (hlr : l ≤ r) (hD : 1 ≤ d) (hD' : d < ⌊((blocks j).P.curr:ℝ)^z.massExp⌋₊)
    (hM : 512 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ ((blocks j).P.curr:ℝ)^(0.0001:ℝ))
    (hBig' : 640 ≤ ((blocks j).P.curr:ℝ)^(0.25:ℝ))
    (hδ : ((blocks j).U.curr:ℝ)*δ/((blocks j).P.curr:ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hB : ((blocks j).P.curr:ℝ)^z.sExp/M ≤ |-(Real.log ψ₂-Real.log ψ₁)/δ|)
    (hB' : |-(Real.log ψ₂-Real.log ψ₁)/δ| ≤ M*((blocks j).P.curr:ℝ)^z.sExp)
    (hθ : ((d:ℝ)/((blocks j).P.curr:ℝ)^(z.widthExp+z.massExp))/M ≤ |θ|)
    (hθ' : |θ| ≤ M*((d:ℝ)/((blocks j).P.curr:ℝ)^(z.widthExp+z.massExp)))
    (hΛ : ((blocks j).P.curr:ℝ)^z.loExp/M ≤ L*δ/((blocks j).U.curr:ℝ))
    (hΛ' : L*δ/((blocks j).U.curr:ℝ) ≤ M*((blocks j).P.curr:ℝ)^z.hiExp)
    (ℓ k : ℤ) (hl : |(ℓ:ℝ)| ≤ 8*((blocks j).P.curr:ℝ)^z.returnExp)
    (hangle : |θ-((ℓ:ℝ)*ω-k)| ≤ 16*((blocks j).P.curr:ℝ)^(z.returnExp-1.5))
    (hgrid : ∀ i ∈ Finset.Icc i₀ i₁, (i:ℝ)/((blocks j).U.curr:ℝ)+X₀ ∈ Icc l r)
    (hcoarse : let u := axisPrefix ω f ⌊((blocks j).P.curr:ℝ)^(0.49999:ℝ)⌋₊
      let B := -(Real.log ψ₂-Real.log ψ₁)/δ
      ∀ x ∈ Icc l r, ∀ y ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u y-B| ≤ |B|/2)
    (hK : 0 ≤ K) (hK' : 3*fineProductVariationConstant K 0.00001 ≤ M) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0) (hχ₁ : ∀ v, |v| ≤ 1 → χ v = 1)
    (hχB : ∀ v, |χ v| ≤ 1) (hχLip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) :
    let P := ((blocks j).P.curr:ℝ)
    let U := ((blocks j).U.curr:ℝ)
    let H := r-l+P^(-z.countExp)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let A := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ
    let phase := fun n : ℝ => signedDifference θ (signedPhase L δ (Shell.realLift u) (Shell.realLift u))
      (n/U+X₀)
    ‖∑ n ∈ Finset.Icc i₀ i₁, (A ((n:ℝ)/U+X₀):ℂ)*signedWave (phase n)‖/U ≤
      signedPairConstant M*H*P^(0.00001:ℝ)/(d:ℝ) := by
  let P := ((blocks j).P.curr:ℝ)
  let U := ((blocks j).U.curr:ℝ)
  let H := r-l+P^(-z.countExp)
  let B := -(Real.log ψ₂-Real.log ψ₁)/δ
  let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
  let A := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ
  let w := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 2 θ
  let V := fineProductVariationConstant K 0.00001 * H*P^z.chiExp*P^(0.00001:ℝ)
  have g := quiet_geometry_of_cell h j hz hδ hleft hright
  have hp := g.p_ge
  have hδmin : 1/2*P^(-(0.5:ℝ)) ≤ δ :=
    (mul_le_mul_of_nonneg_left (pow_order hp (by linarith [g.μ_lo])) (by norm_num)).trans g.shift.1
  have hδmax : δ ≤ M*P^(z.mu/100000-0.5) :=
    g.shift.2.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos_of_large hp _).le)
  have hCoef : 0 ≤ fineProductVariationConstant K 0.00001 := by
    unfold fineProductVariationConstant variationBound
    have := Slow.constant_pos 2
    have := Real.log_nonneg (le_max_left (1:ℝ) (256*4*(2/(1/2)+4)))
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    positivity
  have hV : 0 ≤ V := by dsimp [V,H]; positivity
  obtain ⟨hA,hOne,hFine,hFinePair,hVA,hVW⟩ :=
    quiet_pair_weights h reg j hquiet hz (show (0:ℝ)<0.00001 by norm_num)
      hδ hleft hright hBig' hf hf₁ ht₀ hlr hK χ hχ hχ₁ hχB hχLip (θ := θ)
  refine quiet_signed_pair h reg j hquiet z hz hf hf₁ hsmall (A := A) (w := w) (B := B)
    hlr hD hD' (by linarith) he hM₀ hM₁ hT₀ hT₁ hBig hδmin hδmax hB hB' hθ hθ' hΛ hΛ' ℓ k hl hangle hgrid
    (fun x _ => hA x) (fun x _ => hOne x) hcoarse
    (fun x _ hx => (hFine x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos_of_large hp _).le))
    (fun x _ hx => (hFinePair x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos_of_large hp _).le))
    hV hV hVA hVW ?_
  change V+2*V ≤ M*H*P^z.chiExp*P^(0.00001:ℝ)
  calc
    _ = ((3*fineProductVariationConstant K 0.00001)*H)*P^z.chiExp*P^(0.00001:ℝ) := by dsimp [V]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hK' (by dsimp [H]; positivity)) (pow_pos_of_large hp _).le) (pow_pos_of_large hp _).le

end KAM.III.History
