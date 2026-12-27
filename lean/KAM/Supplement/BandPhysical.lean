import KAM.Supplement.BandGeometry
import KAM.Supplement.BandResponseRates
import KAM.Supplement.BandResponse
import KAM.Supplement.BandExplicit
import KAM.Supplement.BandFreeze

/-! Extract the fixed-degree phase of the true physical observation at
the original paired denominators. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Filter
open scoped Topology
open Wiener (X proj)

theorem band_project_commute (a b : ℕ) (G : X) : proj a (proj b G)=proj b (proj a G) := by
  apply Subtype.ext
  apply lp.ext
  funext i
  simp only [Wiener.proj_apply]
  split_ifs <;> rfl

theorem band_late_ratio {P : ℝ} (hP : 0 < P) :
    P^(0.495:ℝ)/((P^(-0.004:ℝ))^2*P) = P^(-0.497:ℝ) := by
  rw [← Real.rpow_two (P^(-0.004:ℝ)),← Real.rpow_mul hP.le]
  conv_lhs => arg 2; arg 2; rw [← Real.rpow_one P]
  rw [← Real.rpow_add hP,← Real.rpow_sub hP]
  norm_num

theorem band_physical_exact_of {ω γ C : ℝ} (hw : Irrational ω)
    (reg : Shell.Regime ω 2 γ C r) (den next : ℕ → ℕ) (d : ℕ)
    (hTop : Tendsto (fun j : ℕ => (den j:ℝ)) atTop atTop)
    (hPos : ∀ j, 0<den j) (hQ : ∀ j, (next j:ℝ)≤2*(den j:ℝ)^(1.72:ℝ))
    (hSizes : ∀ᶠ j in atTop, (16*(d+1)*(den j:ℝ))≤2*(next j:ℝ))
    (hOff : ∀ᶠ j in atTop, ∀ {a σ c B : ℝ} {X : Strip.Seq},
      0<c → c/(den j:ℝ)≤σ → Energy a X B → ∀ back : Bool,
        let Z := Lattice.drop (den j) (inverse back ω X)
        Mem (a-σ) Z ∧ size (a-σ) Z ≤ (2*Lattice.offCost c)*(den j:ℝ)*B)
    (j₀ : ℝ) (hj₀ : 0<j₀)
    (hCost : ∀ j S : ℕ, 0<S → (S:ℝ)≤2*(next j:ℝ) →
      SingleCost ω ((1/128:ℝ)/S) (j₀*(next j:ℝ)) ∧
      SingleCost ω ((1/512:ℝ)/S) (j₀*(next j:ℝ)))
    (hLow : ∃ K : ℝ, 0<K ∧ ∀ (j H : ℕ) (G : X), ‖G‖≤Shell.small 2 C r →
      (H:ℝ)≤(den j:ℝ)^(0.9999:ℝ) → ∀ m : ℕ, 2≤m → m≤3 →
      let Y := bandDerivative m (axis ω r 0 (proj H G))
      let ρ := (1/64:ℝ)/H
      Mem ρ Y ∧ size ρ Y≤K*(den j:ℝ)^(((m:ℝ)+4-r)/2)*‖G‖) :
    ∃ Cmargin K : ℝ, 0 < Cmargin ∧ 0 < K ∧
      ∀ᶠ j in atTop, ∀ m : ℕ,
        (m:ℝ) ≤ ((d:ℝ)+1)*den j-Cmargin*rad (den j)*den j →
        ∀ (G : X) (L : ℕ), 0 < L → (L:ℝ) ≤ 2*(next j:ℝ) →
          ‖G‖ ≤ rad (den j) → band m G →
          let P := den j
          let H := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
          let u := axis ω r 0 G
          let v := axis ω r 0 (proj H G)
          let F := Jet.unpack r (G-proj H G)
          ∃ b : Strip.Seq, Mem ((1/64:ℝ)/H) b ∧ conv (jacobi ω v) b=unit ∧
            ∃ p : Profile.Phase, degree d p ∧
              Profile.phaseDisplacement P L p=bandPhysicalDisplacement ω P d v b F ∧
              (∀ i : ℤ, ‖p.seq i‖ ≤ K*(P:ℝ)^(0.2462:ℝ)) ∧
              (let E := u-(v+conv (Newton.slope v) (bandPhysicalDisplacement ω P d v b F))
               Mem 0 E ∧ (next j:ℝ)*size 0 E ≤ K*(P:ℝ)^(-0.2276:ℝ)) := by
  obtain ⟨B₀,hB₀,hB⟩ := hLow
  let K₀ := |Shell.K 2 C r|+1
  let Cmargin := (K₀+1)*((d:ℝ)+1)
  let c := 1/(8192*((d:ℝ)+1))
  let m₀ := 2*Real.exp (4*Real.pi)
  let w₀ := 4*(2*(d:ℝ)+1)*m₀
  let e₀ := (50:ℝ)^50/(2*Real.pi/128)^50
  let v₀ := (4/((2*Real.pi*(4*c))^2))*Profile.forceSeriesMass *
    (m₀*(B₀*Real.exp (8*Real.pi*(4*c)*((d:ℝ)+1))/(2*Real.pi)))
  let s₀ := 16*((d:ℝ)+1)
  let K₁ := 32*(76200000*j₀^4*m₀^2*s₀)+
    4*(24*Lattice.offCost c*j₀*w₀+240*Lattice.offCost c*j₀*m₀)+
    8*(68*j₀^2*e₀*w₀)+8*(60*j₀^2*v₀)
  let K₂ := 64*Real.pi*j₀^2*w₀
  let K := K₁+K₂+1
  have hc : 0 < c := by dsimp [c]; positivity
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have hForce : 0 ≤ Profile.forceSeriesMass := tsum_nonneg fun _ => by positivity
  have hv₀ : 0 ≤ v₀ := by
    dsimp [v₀,m₀]
    exact mul_nonneg (mul_nonneg (by positivity) hForce) (by positivity)
  have hw₀ : 0 ≤ w₀ := by dsimp [w₀,m₀]; positivity
  have hm₀ : 0 ≤ m₀ := by dsimp [m₀]; positivity
  have hO := Lattice.offCost_pos hc
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁,e₀,s₀]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  refine ⟨Cmargin,K,by dsimp [Cmargin]; positivity,by dsimp [K]; positivity,?_⟩
  have hRad : Tendsto (fun j => rad (den j)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp hTop
  filter_upwards [hSizes,hOff,
    (tendsto_order.mp hRad).2 _ (lt_min (Shell.small_pos 2 reg.positive r) zero_lt_one)]
    with j hSizes hOff htSmall
  intro m hm G L hL hLQ hG hBG
  dsimp only
  let P := den j
  let Q := next j
  let H := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
  let S := 16*(d+1)*P
  let t := rad P
  let σ := (1/512:ℝ)/S
  let ρ := (1/64:ℝ)/H
  let J := j₀*Q
  let g := proj H G
  let R := G-g
  let F := Jet.unpack r R
  let u := axis ω r 0 g
  let M := size (2/(S:ℝ)) F
  let W := 4*(2*(d:ℝ)+1)*M
  let B := B₀*(P:ℝ)^(0.495:ℝ)
  let V := (4/((2*Real.pi*(4*c))^2))*Profile.forceSeriesMass *
    (M*(B*Real.exp (8*Real.pi*(4*c)*m/P)/(2*Real.pi*t^2*P)))
  let E := Real.exp (-2*Real.pi*(ρ-3*σ)*P)
  have hP : 0 < P := hPos j
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have hp₁ : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hP
  have hQ₀ : 0 ≤ (Q:ℝ) := Nat.cast_nonneg Q
  have ht : 0 < t := by unfold t rad Profile.crossoverT; positivity
  have ht₁ : t ≤ 1 := ((lt_min_iff.mp htSmall).2).le
  have hGsmall := hG.trans ((lt_min_iff.mp htSmall).1).le
  have hgsmall := (Wiener.proj_norm H G).trans hGsmall
  obtain ⟨hH,hHP,hS,hσ,hSep,hρ,hρS,hcσ,hEpow⟩ := band_base_sizes hP d
  have hHS : H ≤ S := hHP.trans (Nat.le_mul_of_pos_left P (by positivity : 0<16*(d+1)))
  have hSQ : (S:ℝ) ≤ 2*(Q:ℝ) := by
    simpa only [S,P,Q,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hSizes
  have hmd : (m:ℝ) ≤ ((d:ℝ)+1)*P :=
    hm.trans (sub_le_self _ (mul_nonneg (mul_nonneg (by positivity : 0≤Cmargin) ht.le) hp.le))
  have hmS : m ≤ S := Nat.cast_le.mp (hmd.trans (by
    dsimp [S]; push_cast; nlinarith only [mul_nonneg (Nat.cast_nonneg d) hp.le,hp.le]))
  have hPm : proj m G=G := band_proj_of_band hBG
  have hgm : proj m g=g := by dsimp [g]; rw [band_project_commute,hPm]
  have hRm : proj m R=R := by dsimp [R]; rw [map_sub,hPm,hgm]
  have hgS : proj S g=g := proj_embed hHS G
  have hRS : proj S R=R := by rw [← hRm]; exact proj_embed hmS R
  have hgR : g+R=G := by dsimp [R]; abel
  have hHpow : (H:ℝ) ≤ (P:ℝ)^(0.9999:ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num))
  have hsol := finite_prefix reg hw le_rfl hH hgsmall (Wiener.proj_idem H G)
  have hρ32 : ρ ≤ (1/32:ℝ)/H := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg H)
  have hu := shrink_solution hsol.1 hρ32
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hDu : size ρ (D u) ≤ K₀*t := by
    refine ((hsol.1.deriv.restrict hρ32).2.trans hsol.2).trans ?_
    have hK := le_abs_self (Shell.K 2 C r)
    calc
      _ ≤ K₀*‖g‖ := mul_le_mul_of_nonneg_right (by dsimp [K₀]; linarith only [hK]) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Wiener.proj_norm H G).trans hG) hK₀.le
  obtain ⟨b,hb,hb₂,hbi,hb₀,_⟩ := slope_reciprocal_small ω hρ₀ hu.deriv hu.small
  have hdd := hB j H G hGsmall hHpow 2 le_rfl (by norm_num)
  have hDD : bandDerivative 2 u=D (D u) := by
    funext i
    simp only [bandDerivative,D,Coeff.diagonal_apply]
    ring
  change Mem ρ (bandDerivative 2 u) ∧ size ρ (bandDerivative 2 u) ≤
    B₀*(P:ℝ)^(((2:ℝ)+4-r)/2)*‖G‖ at hdd
  rw [hDD,show ((2:ℝ)+4-r)/2=0.495 by norm_num [r]] at hdd
  have hBn : 0≤B := mul_nonneg hB₀.le (Real.rpow_nonneg hp.le _)
  have hBnd : size ρ (D (D u)) ≤ B := (hdd.2.trans
     (mul_le_mul_of_nonneg_left (hG.trans ht₁) hBn)).trans_eq (mul_one _)
  have hMargin : (m:ℝ) ≤ (1-(K₀+1)*t)*((d+1:ℕ):ℝ)*P := hm.trans_eq (by
    dsimp [Cmargin,t]; push_cast; ring)
  obtain ⟨hCost₁,hCost₂⟩ := hCost j S hS hSQ
  obtain ⟨p,hpd,hpExact,hpRows,hErr⟩ := band_response_bound_exact reg P S m d hP hS
    hRS hRm hc hcσ hSep hρ hρS (hOff hc hcσ.ge) hCost₂ (mul_nonneg hj₀.le hQ₀) hK₀.le ht
    hBn hMargin hu hdd.1 hBnd hDu hb hb₂ hb₀ hbi hL
  have hF := band_force_tail_cost hP hS hmS G hG
  dsimp only at hF
  rw [hPm] at hF
  have hM : M ≤ m₀*bandScale P := hF.2
  have hW : W ≤ w₀*bandScale P := ((mul_le_mul_of_nonneg_left hM
    (by positivity : 0≤4*(2*(d:ℝ)+1)))).trans_eq (by dsimp [w₀]; ring)
  have hW₀ : 0≤W := mul_nonneg (by positivity) (size_nonneg (2/(S:ℝ)) F)
  have hΓ : 0 ≤ bandScale P := by rw [band_scale_eq hp]; positivity
  have hE : E ≤ e₀*(P:ℝ)^(-1:ℝ) := by
    refine (Real.exp_le_exp.mpr ?_).trans (band_exp_power hp (show 0<2*Real.pi/128 by positivity))
    have hPow : (P:ℝ)^(0.02:ℝ)/128≤(ρ-3*σ)*(P:ℝ) := hEpow
    have h := mul_le_mul_of_nonneg_left hPow (show 0≤2*Real.pi by positivity)
    calc
      -2*Real.pi*(ρ-3*σ)*(P:ℝ) = -(2*Real.pi*((ρ-3*σ)*(P:ℝ))) := by ring
      _ ≤ -(2*Real.pi*((P:ℝ)^(0.02:ℝ)/128)) := neg_le_neg h
      _ = -(2*Real.pi/128*(P:ℝ)^(0.02:ℝ)) := by ring
  have hV₀ : 0≤V := by
    dsimp [V]
    exact mul_nonneg (mul_nonneg (by positivity) hForce)
      (mul_nonneg (size_nonneg (2/(S:ℝ)) F) (by positivity))
  have hV : V ≤ v₀*bandScale P*(P:ℝ)^(-0.497:ℝ) := by
    have hExpo : Real.exp (8*Real.pi*(4*c)*m/P) ≤ Real.exp (8*Real.pi*(4*c)*((d:ℝ)+1)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ hp]
      exact (mul_le_mul_of_nonneg_left hmd (by positivity)).trans_eq (by ring)
    have HR : B/(2*Real.pi*t^2*P) = (B₀/(2*Real.pi))*(P:ℝ)^(-0.497:ℝ) := by
      dsimp [B,t,rad,Profile.crossoverT]
      rw [← band_late_ratio hp]
      rw [div_mul_div_comm,← mul_assoc]
    have hVpre : V ≤ (4/((2*Real.pi*(4*c))^2))*Profile.forceSeriesMass *
      ((m₀*bandScale P)*(B*Real.exp (8*Real.pi*(4*c)*((d:ℝ)+1))/(2*Real.pi*t^2*P))) := by
      have hExpo₁ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hExpo hBn)
        (show 0≤2*Real.pi*t^2*(P:ℝ) by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hM hExpo₁ (by positivity)
        (mul_nonneg hm₀ hΓ)) (mul_nonneg (by positivity) hForce)
    refine hVpre.trans_eq ?_
    dsimp [v₀]
    rw [mul_comm B,mul_div_assoc,HR]
    ring
  have hStripSmall : (1/64:ℝ)/S ≤ ρ :=
    div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hH) (Nat.cast_le.mpr hHS)
  have hCol := column_jacobi reg hw le_rfl hS hgsmall hgS hRS (hb.restrict hStripSmall).1 hbi hb₀
  have hFreeze := band_frozen_response reg hw hS hgsmall (hgR.symm ▸ hGsmall) hgS hRS hCost₁ hCost₂
  dsimp only at hFreeze
  rw [hgR,hCol,show (1/256:ℝ)/(S:ℝ)=2*σ by dsimp [σ]; ring] at hFreeze
  change Profile.phaseDisplacement P L p=bandPhysicalDisplacement ω P d u b F at hpExact
  dsimp only at hErr
  rw [hpExact] at hErr
  have hSum := hFreeze.1.add hErr.1
  have hSumEq : (axis ω r 0 G-u-JacobiResponse ω u b (compose F u))+
      (JacobiResponse ω u b (compose F u)-conv (Newton.slope u) (bandPhysicalDisplacement ω P d u b F)) =
        axis ω r 0 G-(u+conv (Newton.slope u) (bandPhysicalDisplacement ω P d u b F)) := by abel
  change Mem (2*σ) (_+_) ∧ size (2*σ) (_+_) ≤ _ at hSum
  rw [hSumEq] at hSum
  refine ⟨b,hb,hbi,p,hpd,hpExact,?_,?_⟩
  · intro i
    have hAb := band_amplitude_power hp hQ₀ (hQ j)
    have h₁ : (2*Real.pi*L)*(2*J^2*W) ≤ (8*Real.pi*j₀^2*w₀)*((Q:ℝ)^3*bandScale P) := by
      calc
        _ ≤ (2*Real.pi*(2*(Q:ℝ)))*(2*J^2*(w₀*bandScale P)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLQ (by positivity))
            (mul_le_mul_of_nonneg_left hW (by positivity))
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg J)) hW₀) (by positivity)
        _ = _ := by dsimp [J]; ring
    calc
      ‖p.seq i‖ ≤ (2*Real.pi*L)*(2*J^2*W) := hpRows i
      _ ≤ (8*Real.pi*j₀^2*w₀)*((Q:ℝ)^3*bandScale P) := h₁
      _ ≤ (8*Real.pi*j₀^2*w₀)*(8*(P:ℝ)^(0.2462:ℝ)) :=
        mul_le_mul_of_nonneg_left hAb (by positivity)
      _ = K₂*(P:ℝ)^(0.2462:ℝ) := by dsimp [K₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
  · have hRestr := hSum.1.restrict (show 0≤2*σ from mul_nonneg (by norm_num) hσ.le)
    refine ⟨hRestr.1,(mul_le_mul_of_nonneg_left (hRestr.2.trans (hSum.2.trans
      (add_le_add hFreeze.2 hErr.2))) hQ₀).trans ?_⟩
    have hRates := band_response_rates hp hp₁ hQ₀ (hQ j) hc
      (size_nonneg (2/(S:ℝ)) F) hW₀ hV₀ (show 0≤E from (Real.exp_pos _).le)
      (mul_nonneg hj₀.le hQ₀) (Nat.cast_nonneg S) hm₀ hw₀ hv₀
      (show 0≤e₀ by dsimp [e₀]; positivity) hj₀.le (show 0≤s₀ by dsimp [s₀]; positivity)
      hM hW hV hE le_rfl (show (S:ℝ)≤s₀*P by simp only [S,s₀,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,le_refl])
    exact hRates.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity))

theorem band_physical {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (d : ℕ) :
    ∃ Cmargin K : ℝ, 0 < Cmargin ∧ 0 < K ∧
      ∀ᶠ j in atTop, ∀ m : ℕ,
        (m:ℝ) ≤ ((d:ℝ)+1)*sp.P j-Cmargin*rad (sp.P j)*sp.P j →
        ∀ (G : X) (L : ℕ), 0 < L → (L:ℝ) ≤ 2*(sp.Q j:ℝ) →
          ‖G‖ ≤ rad (sp.P j) → band m G →
          let P := sp.P j
          let u := axis ω r 0 G
          let v := axis ω r 0 (proj ⌊(P:ℝ)^(0.98:ℝ)⌋₊ G)
          ∃ p : Profile.Phase, degree d p ∧
            (∀ i : ℤ, ‖p.seq i‖ ≤ K*(P:ℝ)^(0.2462:ℝ)) ∧
            (let E := u-(v+conv (Newton.slope v) (Profile.phaseDisplacement P L p))
             Mem 0 E ∧ (sp.Q j:ℝ)*size 0 E ≤ K*(P:ℝ)^(-0.2276:ℝ)) := by
  have hSizes := band_eventual_sizes sp d
  have hInv : ∀ᶠ j in atTop, ∀ {a σ c B : ℝ} {X : Strip.Seq},
      0<c → c/(sp.P j:ℝ)≤σ → Energy a X B → ∀ back : Bool,
        let Z := Lattice.drop (sp.P j) (inverse back ω X)
        Mem (a-σ) Z ∧ size (a-σ) Z ≤ (2*Lattice.offCost c)*(sp.P j:ℝ)*B := by
    filter_upwards [band_q_wide sp,hSizes] with j hWide hSize
    intro a σ c B X hc hσ hX back
    exact band_inverse_off sp j hWide.1 hSize.2 hc hσ hX back
  obtain ⟨C₀,K,hC₀,hK,hMain⟩ := band_physical_exact_of hw reg sp.P sp.Q d
    (Flow.p_top sp) (fun _ => SparsePairs.den_pos hw _) (fun j => (sp.Q_bounds j).2)
    (hSizes.mono fun _ h => h.1) hInv Profile.testInverseConstant Profile.testInverseConstant_pos
    (Profile.test_prefix_cost sp) (band_low_jet sp reg)
  refine ⟨C₀,K,hC₀,hK,?_⟩
  filter_upwards [hMain] with j hj
  intro m hm G L hL hLQ hG hBand
  obtain ⟨b,_,_,p,hp,he,hpRows,hErr⟩ := hj m hm G L hL hLQ hG hBand
  dsimp only at he hErr ⊢
  rw [← he] at hErr
  exact ⟨p,hp,hpRows,hErr⟩

end KAM.Supplement
