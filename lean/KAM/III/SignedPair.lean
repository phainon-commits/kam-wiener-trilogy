import KAM.III.SignedPhaseError
import KAM.III.SignedAssemble
import KAM.III.LedgerSignedTotal

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Finset Set

def signedDegreeConstant : ℝ := 5+4*(Real.log 8+200000)/Real.log 2

def signedPairBudgetConstant (M : ℝ) := 32*M^8*(1+2*KAM.II.Packet.unitSlope)+
  130*signedDegreeConstant+M+1

def signedPairConstant (M : ℝ) :=
  (35+3*signedLogConstant)*(signedPairBudgetConstant M)^3+6*signedPairBudgetConstant M

theorem signed_degree_bound {P : ℝ} (hP : 1 ≤ P) {n : ℕ}
    (hn : (n:ℝ) ≤ 1+(Real.log 8+2*Real.log P)/Real.log 2) :
    4*(n:ℝ)+1 ≤ signedDegreeConstant*P^(0.00001:ℝ) := by
  let Q := P^(0.00001:ℝ)
  have hQ : 1 ≤ Q := Real.one_le_rpow hP (by norm_num)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h₈ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
  have hlog := signed_log_budget hP (by norm_num : (0:ℝ)<0.00001)
  change Real.log P ≤ Q/(0.00001:ℝ) at hlog
  rw [show Q/(0.00001:ℝ)=100000*Q by ring] at hlog
  have H : Real.log 8+2*Real.log P ≤ (Real.log 8+200000)*Q := by
    linarith only [hlog,le_mul_of_one_le_right h₈ hQ]
  have H' := div_le_div_of_nonneg_right H h₂.le
  have H'' := le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 5) hQ
  change 4*(n:ℝ)+1 ≤ signedDegreeConstant*Q
  let K := (Real.log 8+200000)/Real.log 2
  have hK : (Real.log 8+2*Real.log P)/Real.log 2 ≤ K*Q := H'.trans_eq (by dsimp [K]; ring)
  have he : signedDegreeConstant=5+4*K := by unfold signedDegreeConstant K; ring
  rw [he,add_mul,mul_assoc]
  linarith only [hn,hK,H'']

theorem signed_discard_budget {P U H width T D d M R η : ℝ} {z : Ledger.Point}
    (hP : 1 ≤ P) (hz : Ledger.Domain z)
    (hU : 0 < U) (hmesh : P^(0.5:ℝ) ≤ 2*U)
    (_hH : 0 ≤ H) (hd : 1 ≤ d) (hd' : d ≤ P^z.massExp) (hM : 2 ≤ M)
    (hR : R=P^z.taylorExp) (hη : 0 < η) (hT : T=(M/2)*η) (hD : D=(M/2)*η*R*d)
    {degree : ℕ} (hcount : width*(4*(degree:ℝ)+1) ≤ signedPairBudgetConstant M*H*R*P^(0.00001:ℝ))
    (hwidth : 0 ≤ width) :
    width*(4*(degree:ℝ)/U+(4*(degree:ℝ)+1)*(2*T/D+1/U)) ≤
      6*signedPairBudgetConstant M*H*P^(0.00001:ℝ)/d := by
  let C := signedPairBudgetConstant M
  let Q := P^(0.00001:ℝ)
  have hp := zero_lt_one.trans_le hP
  have hpR : 0 < R := hR.symm ▸ pow_pos_of_large hP _
  have hdp : 0 < d := by linarith
  have hm : 0 < M/2 := by linarith
  have hRdu : R*d ≤ 2*U := by
    calc
      _ ≤ P^z.taylorExp*P^z.massExp := mul_le_mul hR.le hd' hdp.le (pow_pos_of_large hP _).le
      _ ≤ _ := by
        rw [← Real.rpow_add hp]
        exact (pow_order hP (Ledger.signed_bounds hz).taylor_mass.le).trans hmesh
  have hU' : 1/U ≤ 2/(R*d) :=
    (div_le_div_iff₀ hU (mul_pos hpR hdp)).mpr (by linarith)
  have hTD : 2*T/D=2/(R*d) := by
    rw [hT,hD]
    field_simp [hpR.ne',hdp.ne',hη.ne',(show M ≠ 0 by linarith)]
  rw [hTD]
  calc
    _ ≤ width*((4*(degree:ℝ)+1)*(6/(R*d))) := by
      apply mul_le_mul_of_nonneg_left _ hwidth
      have hD₁ := mul_le_mul_of_nonneg_left hU' (show 0 ≤ 4*(degree:ℝ) by positivity)
      have hD₂ := mul_le_mul_of_nonneg_left (add_le_add_left hU' (2/(R*d)))
        (show 0 ≤ 4*(degree:ℝ)+1 by positivity)
      have hR' : 0 ≤ 2/(R*d) := by positivity
      simp only [div_eq_mul_inv] at hD₁ hD₂ hR' ⊢
      nlinarith only [hD₁,hD₂,hR']
    _ ≤ (C*H*R*Q)*(6/(R*d)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp [hpR.ne',hdp.ne']; ring

set_option maxHeartbeats 600000 in
theorem physical_signed_pair {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (hsmall : 4*rotationGlobalConstant C*‖f‖ ≤ 1)
    {l r X₀ M δ B θ L : ℝ} {d : ℕ} {i₀ i₁ : ℤ} {A w : ℝ → ℝ}
    (hlr : l ≤ r) (hD : 1 ≤ d) (hD' : d < ⌊(h.P (j+1):ℝ)^z.massExp⌋₊)
    (hM : 2 ≤ M) (he : Real.exp 1 ≤ M) (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hT₀ : rotatedTaylorCost₀ ≤ M/8) (hT₁ : rotatedTaylorCost₁ ≤ M/8)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hδmin : 1/2*(h.P (j+1):ℝ)^(-(0.5:ℝ)) ≤ δ)
    (hδmax : δ ≤ M*(h.P (j+1):ℝ)^(z.mu/100000-0.5))
    (hB : (h.P (j+1):ℝ)^z.sExp/M ≤ |B|) (hB' : |B| ≤ M*(h.P (j+1):ℝ)^z.sExp)
    (hθ : ((d:ℝ)/(h.P (j+1):ℝ)^(z.widthExp+z.massExp))/M ≤ |θ|)
    (hθ' : |θ| ≤ M*((d:ℝ)/(h.P (j+1):ℝ)^(z.widthExp+z.massExp)))
    (hΛ : (h.P (j+1):ℝ)^z.loExp/M ≤ L*δ/(h.U (j+1):ℝ))
    (hΛ' : L*δ/(h.U (j+1):ℝ) ≤ M*(h.P (j+1):ℝ)^z.hiExp)
    (ℓ k : ℤ) (hl : |(ℓ:ℝ)| ≤ 8*(h.P (j+1):ℝ)^z.returnExp)
    (hangle : |θ-((ℓ:ℝ)*ω-k)| ≤ 16*(h.P (j+1):ℝ)^(z.returnExp-1.5))
    (hgrid : ∀ i ∈ Finset.Icc i₀ i₁, (i:ℝ)/(h.U (j+1):ℝ)+X₀ ∈ Icc l r)
    (hA : ∀ t ∈ Icc l r, |A t| ≤ 1)
    (hOne : ∀ x ∈ Icc l r, A x ≠ 0 → w x=1)
    (hcoarse : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc l r, ∀ y ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u y-B| ≤ |B|/2)
    (hFine : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc l r, w x ≠ 0 → |chordLog u δ x-B| ≤ M*(h.P (j+1):ℝ)^(-z.betaExp))
    (hFinePair : let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc l r, A x ≠ 0 →
        |signedDifference θ (chordLog u δ) x| ≤ (M/8)*(h.P (j+1):ℝ)^(-z.betaExp))
    {Av Wv : ℝ} (hAv : 0 ≤ Av) (hWv : 0 ≤ Wv)
    (hVa : ∀ (n : ℕ) (v : ℕ → ℝ), Monotone v → (∀ t, v t ∈ Icc l r) →
      partitionVariation A n v ≤ Av)
    (hVw : ∀ (n : ℕ) (v : ℕ → ℝ), Monotone v → (∀ t, v t ∈ Icc l r) →
      partitionVariation w n v ≤ Wv)
    (hVar :
      let P := (h.P (j+1):ℝ)
      Av+2*Wv ≤ M*(r-l+P^(-z.countExp))*P^z.chiExp*P^(0.00001:ℝ)) :
    let P := (h.P (j+1):ℝ)
    let U := (h.U (j+1):ℝ)
    let H := r-l+P^(-z.countExp)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let phase := fun n : ℝ => signedDifference θ (signedPhase L δ (Shell.realLift u) (Shell.realLift u))
      (n/U+X₀)
    ‖∑ n ∈ Finset.Icc i₀ i₁, (A ((n:ℝ)/U+X₀):ℂ)*signedWave (phase n)‖/U ≤
      signedPairConstant M*H*P^(0.00001:ℝ)/(d:ℝ) := by
  classical
  let P := (h.P (j+1):ℝ)
  let U := (h.U (j+1):ℝ)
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
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hU : 0 < U := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have hmesh := (h.U_square_comparison (j+1)).2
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
    obtain ⟨n,poly,hnd,hn,ht⟩ := signed_physical_taylor h reg j z hz hf hf₁ hsmall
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
    refine signed_physical_proxy h reg j z hz hf hf₁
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
    exact signed_phase_error_budget h reg j hz hf hf₁ hM he hδ hΛ₀ hζ₀ hM₀ hBig hδmax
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

end KAM.III
