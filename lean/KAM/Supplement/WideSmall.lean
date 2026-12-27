import KAM.Supplement.WideJetLow
import KAM.Supplement.WideSlope
import KAM.Supplement.BandSmallScore

/-! Sharp sampling bound in the small displacement case. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter
open scoped Topology

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

open KAM.III.Profile

theorem band_linear_offR {ω : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw) (j : ℕ)
    (hPQ : 8*sp.P j < sp.Q j) (hNQ : 8*cut (sp.P j) ≤ sp.Q j)
    (G : X) (hG : ‖G‖ ≤ rad (sp.P j))
    (hHN : ⌊(sp.P j:ℝ)^(0.8:ℝ)⌋₊ ≤ cut (sp.P j)) :
    let P := sp.P j
    let Q := sp.Q j
    let N := cut P
    let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
    let F := Jet.unpack r (proj N G-proj H G)
    let U := Lattice.drop P (flat ω F)
    Mem 0 U ∧ (Q:ℝ)*size 0 U ≤ 4*(P:ℝ)^(-0.292:ℝ) := by
  let P := sp.P j
  let Q := sp.Q j
  let p : ℝ := P
  let N := cut P
  let H := ⌊p^(0.8:ℝ)⌋₊
  let f := proj N G-proj H G
  let F := Jet.unpack r f
  let U := Lattice.drop P (flat ω F)
  let c := p^(-2.008:ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpt (i : ℤ) : weight 0 i*‖U i‖ ≤ c*(Wiener.weight r i*‖F i‖) := by
    rw [weight_real,one_mul]
    by_cases hi : i ∈ Lattice.off P
    · have hval : U i = flat ω F i := Set.indicator_of_mem hi _
      rw [hval,flat_norm]
      by_cases hib : i.natAbs ≤ H
      · have hiN : i.natAbs ≤ N := hib.trans hHN
        have hh : F i = 0 := by rw [show F i = Jet.unpack r (proj N G-proj H G) i from rfl,
          band_tail_coeff,if_pos hib,if_pos hiN,sub_self]
        simp only [hh,norm_zero,mul_zero,le_refl]
      by_cases hiN : i.natAbs ≤ N
      · have hiAbs : |(i:ℝ)| ≤ N := by
          rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
          exact Nat.cast_le.mpr hiN
        have hNQ' : 8*(N:ℝ) ≤ Q := by
          have hₙ : 8*N ≤ Q := hNQ
          exact_mod_cast hₙ
        have hiQ := (mul_le_mul_of_nonneg_left hiAbs (by norm_num : (0:ℝ) ≤ 8)).trans hNQ'
        have hInv := slope_off_divisorR sp j hPQ hiQ hi
        have hInv₂ := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hInv 2
        have hiA : p^(0.8:ℝ) ≤ (i.natAbs:ℝ) := (Nat.lt_floor_add_one _).le.trans (by
          change (H:ℝ)+1 ≤ (i.natAbs:ℝ)
          rw [← Nat.cast_succ]
          exact Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge hib)))
        have hi0 : 0 < i.natAbs := Int.natAbs_pos.mpr (Lattice.off_ne hi)
        have he := Real.rpow_le_rpow (by positivity) hiA (by norm_num [r] : 0 ≤ r)
        rw [← Real.rpow_mul hp.le,show (0.8:ℝ)*r=4.008 by norm_num [r]] at he
        have hW : Wiener.weight r i = (i.natAbs:ℝ)^r := by
          unfold Wiener.weight
          rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,
            max_eq_right (Nat.one_le_cast.mpr hi0)]
        have hPow : p^2 ≤ c*Wiener.weight r i := by
          rw [hW]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left he hc)
          rw [show c*p^(4.008:ℝ)=p^2 by
            dsimp [c]; rw [← Real.rpow_add hp,show (-2.008:ℝ)+4.008=2 by norm_num,Real.rpow_two]]
        rw [← mul_assoc]
        change ‖symbol ω i‖⁻¹ ^ 2 * ‖F i‖ ≤ _
        exact mul_le_mul_of_nonneg_right (hInv₂.trans hPow) (norm_nonneg (F i))
      · have hh : F i = 0 := by rw [show F i = Jet.unpack r (proj N G-proj H G) i from rfl,
          band_tail_coeff,if_neg hib,if_neg hiN,sub_zero]
        simp only [hh,norm_zero,mul_zero,le_refl]
    · have hh : U i = 0 := Set.indicator_of_notMem hi _
      rw [hh,norm_zero]
      exact mul_nonneg hc (mul_nonneg (Wiener.weight_pos _ _).le (norm_nonneg _))
  have hFmem : Wiener.Mem (Wiener.weight r) F := Wiener.mem_coeff (Wiener.weight_pos r) f.val
  have hM : Summable (fun i => c*(Wiener.weight r i*‖F i‖)) := hFmem.mul_left c
  have hU : Mem 0 U := Summable.of_nonneg_of_le (fun i => mass_nonneg _ _ _) hpt hM
  have hB := hU.tsum_le_tsum hpt hM
  rw [tsum_mul_left,← show ‖f‖ = ∑' i, Wiener.weight r i * ‖F i‖ from Jet.unpack_norm r f] at hB
  have hF : ‖f‖ ≤ 2*rad P := by
    have hN := (Wiener.proj_norm N G).trans hG
    have hH₀ := (Wiener.proj_norm H G).trans hG
    exact (norm_sub_le _ _).trans (by linarith only [hN,hH₀])
  have hQ := (sp.Q_bounds j).2
  have hE : (2*p^(1.72:ℝ))*(c*(2*rad P)) = 4*p^(-0.292:ℝ) := by
    change (2*p^(1.72:ℝ))*(p^(-2.008:ℝ)*(2*p^(-0.004:ℝ))) = _
    calc
      _ = 4*(p^(1.72:ℝ)*p^(-2.008:ℝ)*p^(-0.004:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; norm_num
  have ht := mul_le_mul hQ (mul_le_mul_of_nonneg_left hF hc) (mul_nonneg hc (norm_nonneg _))
    (show 0 ≤ 2*p^(1.72:ℝ) by positivity)
  exact ⟨hU,(mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg Q)).trans (ht.trans_eq hE)⟩

theorem band_small_physicalR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) (s : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ (G : X) (L : ℕ),
      0 < L → ‖G‖ ≤ rad (sp.P j) → lattice (sp.P j) s G →
      jetA ω G (cut (sp.P j)) < (sp.P j:ℝ)^(-1.147:ℝ) →
      let P := sp.P j
      let Q := sp.Q j
      let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
      ∃ p : Profile.Phase, sparse s p ∧ degree (cut P) p ∧
        let R := axis ω r 0 (proj (cut P) G) - axis ω r 0 (proj H G) - Profile.phaseDisplacement P L p
        Mem 0 R ∧ (Q:ℝ)*size 0 R ≤ K*(P:ℝ)^(-0.000599:ℝ) := by
  obtain ⟨K,hK,hSmall⟩ := jet_small_linearR sp reg
  refine ⟨K+4,by positivity,?_⟩
  filter_upwards [hSmall,slope_q_wideR sp,sp.crossover_bracket,
    sp.p_top.eventually (eventually_gt_atTop (1:ℝ))] with j hh hwδ hb hp₁
  intro G L hL hG hs hA
  let P := sp.P j
  let Q := sp.Q j
  let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
  let N := cut P
  let w := flat ω (Jet.unpack r (proj N G-proj H G))
  let l := axis ω r 0 (proj N G)-axis ω r 0 (proj H G)
  have hp : 0 < P := ReadyPairs.den_pos hw _
  have hpow : (P:ℝ)^(0.8:ℝ) < P := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hp₁
      (by norm_num : (0.8:ℝ) < 1)
  have hHP : H < P := Nat.cast_lt.mp ((Nat.floor_le (by positivity)).trans_lt hpow)
  have hHN : H ≤ N := by
    dsimp [N,cut,P] at *
    omega
  obtain ⟨p,hps,hpd,hpR⟩ := band_tail_lattice_phase (ω := ω) hp (Nat.cast_pos.mpr hL) hHN G hs
  have ha := hh G hG hHN hA.le
  have hf := band_linear_offR sp j hwδ.1 hwδ.2.le G hG hHN
  have he : l-Profile.phaseDisplacement P L p = (l-w)+Lattice.drop P w := by
    rw [show Profile.phaseDisplacement P L p = Lattice.keep P w from hpR]
    calc
      _ = l-(Lattice.keep P w+Lattice.drop P w)+Lattice.drop P w := by abel
      _ = _ := by rw [Lattice.split]
  refine ⟨p,hps,hpd,?_⟩
  change Mem 0 (l-Profile.phaseDisplacement P L p) ∧
    (Q:ℝ)*size 0 (l-Profile.phaseDisplacement P L p) ≤ _
  rw [he]
  have hR := ha.1.add hf.1
  refine ⟨hR.1,(mul_le_mul_of_nonneg_left hR.2 (Nat.cast_nonneg Q)).trans ?_⟩
  rw [mul_add]
  have hlt : (P:ℝ)^(-0.292:ℝ) ≤ (P:ℝ)^(-0.000599:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp₁.le (by norm_num)
  have h₄ := hf.2.trans (mul_le_mul_of_nonneg_left hlt (by norm_num))
  exact (add_le_add ha.2 h₄).trans_eq (by ring)

theorem sample_small_upperR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (G : X) (L : ℕ),
      (sp.Q j:ℝ)/2 ≤ L → (L:ℝ) ≤ 2*(sp.Q j:ℝ) → ‖G‖ ≤ rad (sp.P j) →
      lattice (sp.P j) s G → jetA ω G (cut (sp.P j)) < (sp.P j:ℝ)^(-1.147:ℝ) →
      sampleScore (sp.P j) (sp.Q j) L (axis ω r 0 (proj (cut (sp.P j)) G)) ≤ Zsharp s+ε := by
  obtain ⟨K₁,hK₁,hPhysical⟩ := band_small_physicalR sp reg s
  obtain ⟨K₂,hK₂,hCurv⟩ := band_small_curvatureR sp reg
  let A := 8*Real.pi*K₂
  let E := A+16*Profile.mass*(1+A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hδLim : Tendsto (fun j => (Zsharp s*E)*(sp.P j:ℝ)^(-0.0005:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.0005)).comp sp.p_top)
  have hφLim : Tendsto (fun j => (Profile.mass*(4*Real.pi*K₁))*(sp.P j:ℝ)^(-0.000599:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.000599)).comp sp.p_top)
  filter_upwards [hPhysical,hCurv, (tendsto_order.mp hδLim).2 (ε/2) (by positivity),
    (tendsto_order.mp hφLim).2 (ε/2) (by positivity),
    (tendsto_order.mp (jet_rad_tendstoR sp)).2 _ (Shell.small_pos 2 reg.positive r)] with j hPhys hc hδL hφL hSmall
  intro G L hL₁ hL₂ hG hSupport hSmallA
  let P := sp.P j
  let Q := sp.Q j
  let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
  let N := cut P
  let u := axis ω r 0 (proj N G)
  let v := axis ω r 0 (proj H G)
  have hP : 0 < P := ReadyPairs.den_pos hw _
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hL : 0 < L := Nat.cast_pos.mp ((half_pos hQ).trans_le hL₁)
  have hH : 0 < H := Nat.floor_pos.mpr (Real.one_le_rpow (Nat.one_le_cast.mpr hP) (by norm_num))
  have hV := (finite_prefix reg hw le_rfl hH ((Wiener.proj_norm H G).trans (hG.trans hSmall.le))
    (Wiener.proj_idem H G)).1
  have hv : Mem 0 v := (hV.mem.restrict (by positivity)).1
  have hvD : Mem 0 (D v) := (hV.deriv.restrict (by positivity)).1
  have hvr : RealSeq v := (Jet.unpack_real _ _).2
  obtain ⟨p,hps,hpd,hR⟩ := hPhys G L hL hG hSupport hSmallA
  let V := v+phaseDisplacement P L p
  have hvPhase := band_phase_displacement_mem P N L p hpd
  have hV0 : Mem 0 V := (hv.add hvPhase).1
  have hVR : RealSeq V := hvr.plus (phaseDisplacement_real P L p)
  have he : u-V = u-v-phaseDisplacement P L p := by dsimp [V]; abel
  have hu : Mem 0 u := by
    have hh := hR.1.add hV0
    rw [← he,sub_add_cancel] at hh
    exact hh.1
  have hur : RealSeq u := (Jet.unpack_real _ _).2
  have hcurv : Mem 0 (D (D v)) ∧ size 0 (D (D v)) ≤ K₂*(P:ℝ)^(0.2785:ℝ) := by
    have hEq : bandDerivative 2 v = D (D v) := by
      funext i
      simp only [bandDerivative,D,Coeff.diagonal_apply]
      ring
    have h := hc G hG hSmallA
    change Mem 0 (bandDerivative 2 v) ∧ size 0 (bandDerivative 2 v) ≤ K₂*(P:ℝ)^(0.2785:ℝ) at h
    rwa [hEq] at h
  have hSl : 2*Real.pi*L*size 0 (D (D v)) ≤ A*(P:ℝ)^(1.9985:ℝ) := by
    have hQ' := mul_le_mul_of_nonneg_left (sp.Q_bounds j).2 (by norm_num : (0:ℝ) ≤ 2)
    have hL' : (L:ℝ) ≤ 4*(P:ℝ)^(1.72:ℝ) := (hL₂.trans hQ').trans_eq (by ring)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hL' (by positivity)) hcurv.2
      (size_nonneg _ _) (by positivity)).trans_eq ?_
    unfold A
    calc
      _ = 8*Real.pi*K₂*((P:ℝ)^(1.72:ℝ)*(P:ℝ)^(0.2785:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hP)]; norm_num
  let f (x : ℝ) := eval (carrier (L:ℤ) v) x
  have hf : Continuous f := (mem_carrier hv le_rfl _).continuous_eval le_rfl
  have hfm (x : ℝ) : ‖f x‖ ≤ 1 := ((carrier_axis hv hvr le_rfl L).2 x).le
  have hZ : 0 ≤ Zsharp s := (weight_nonneg 1).trans (W_le_Zsharp s)
  have hM (T : Finset ℤ) : (∑ i ∈ T, ‖unitCoeff f ((Q:ℤ)+i*(P:ℤ))‖) ≤
      1+E*(P:ℝ)^(-0.0005:ℝ) := by
    have h := band_carrier_mass hv hvr hvD hcurv.1 hP Q L (δ := (P:ℝ)^(0.9995:ℝ))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hP) _) hSl T
    have hE := band_small_mass_budget hP hA.le
    have he' (i : ℤ) : unitCoeff f i = carrier (L:ℤ) v i := by
      simpa only [f,unitCoeff,← wave_conjugate] using ((mem_carrier hv le_rfl _).fourier le_rfl i)
    simpa only [he'] using h.trans (add_le_add le_rfl hE)
  have hVS := band_full_convolution p f (P:ℤ) (Q:ℤ) hf hfm hZ (B_le_Zsharp hps) hM
  have hRow (i : ℤ) : unitCoeff (fun x => phaseExp p ((P:ℝ)*x)*f x) i = carrier (L:ℤ) V i := by
    rw [unitCoeff]
    dsimp only [f]
    simp_rw [← band_phase_displacement_carrier hP hL p hpd hv]
    simpa only [← wave_conjugate] using (mem_carrier hV0 le_rfl (L:ℤ)).fourier le_rfl i
  have hVscore : sampleScore P Q L V ≤ Zsharp s+ε/2 := by
    simp_rw [Int.cast_natCast,hRow] at hVS
    exact hVS.trans (by linarith only [show Zsharp s*E*(P:ℝ)^(-0.0005:ℝ) ≤ ε/2 from hδL.le])
  have hPerturb := band_sample_perturb hu hV0 hur hVR P Q L
  have hErr : Profile.mass*(2*Real.pi*L*size 0 (u-V)) ≤ ε/2 := by
    rw [he]
    have ht := mul_le_mul_of_nonneg_right hL₂ (size_nonneg 0 (u-v-phaseDisplacement P L p))
    have hT := hR.2
    have hMul := mul_le_mul_of_nonneg_left hT
      (show 0 ≤ Profile.mass*(4*Real.pi) from mul_nonneg mass_nonneg (by positivity))
    refine (show _ ≤ Profile.mass*(4*Real.pi)*((Q:ℝ)*size 0 (u-v-phaseDisplacement P L p)) by
      nlinarith only [mul_le_mul_of_nonneg_left ht
        (show 0 ≤ Profile.mass*(2*Real.pi) from mul_nonneg mass_nonneg (by positivity))]).trans
        (hMul.trans ?_)
    nlinarith only [hφL.le]
  exact hPerturb.trans (by linarith only [hVscore,hErr])

end KAM.Supplement
