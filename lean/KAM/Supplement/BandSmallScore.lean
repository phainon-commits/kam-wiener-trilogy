import KAM.Supplement.BandSmallPhysical
import KAM.Supplement.BandInterpolation
import KAM.Supplement.BandStationaryMass
import KAM.Supplement.BandConvolution
import KAM.Supplement.VarBounds

/-! The small-displacement upper bound on the physical sampled score. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile Filter
open scoped Topology
open Wiener (X proj)

theorem band_small_mass_budget {P : ℕ} (hP : 0 < P) {A : ℝ} (hA : 0 ≤ A) :
    bandMassError P ((P:ℝ)^(0.9995:ℝ)) (A*(P:ℝ)^(1.9985:ℝ)) ≤
      (A+16*Profile.mass*(1+A))*(P:ℝ)^(-0.0005:ℝ) := by
  let p : ℝ := P
  have hp : 0 < p := Nat.cast_pos.mpr hP
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr hP
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.two_le_pi]
  have hpπ : p^2 ≤ (2*Real.pi*p)^2 := pow_le_pow_left₀ hp.le
    (le_mul_of_one_le_left hp.le hπ) _
  have hD : (p^(0.9995:ℝ))^2 = p^(1.999:ℝ) := by
    rw [← Real.rpow_two (p^(0.9995:ℝ)),← Real.rpow_mul hp.le]; norm_num
  have h₁ : A*p^(1.9985:ℝ)/p^(1.999:ℝ) = A*p^(-0.0005:ℝ) := by
    rw [mul_div_assoc,← Real.rpow_sub hp]; norm_num
  have h₂ : (p^(1.999:ℝ)+A*p^(1.9985:ℝ))*(16*Profile.mass)/p^2 =
      (p^(-0.001:ℝ)+A*p^(-0.0015:ℝ))*(16*Profile.mass) := by
    rw [mul_div_right_comm,add_div,mul_div_assoc,← Real.rpow_two p,← Real.rpow_sub hp,← Real.rpow_sub hp]
    norm_num
  unfold bandMassError
  change A*p^(1.9985:ℝ)/(p^(0.9995:ℝ))^2+
    ((p^(0.9995:ℝ))^2+A*p^(1.9985:ℝ))*(16*Profile.mass)/(2*Real.pi*p)^2 ≤ _
  rw [hD,h₁]
  have hm : 0 ≤ 16*Profile.mass := mul_nonneg (by norm_num) mass_nonneg
  have hNum : 0 ≤ (p^(1.999:ℝ)+A*p^(1.9985:ℝ))*(16*Profile.mass) :=
    mul_nonneg (by positivity) hm
  have h₂' := div_le_div_of_nonneg_left hNum (sq_pos_of_pos hp) hpπ
  rw [h₂] at h₂'
  have h₃ : p^(-0.001:ℝ)+A*p^(-0.0015:ℝ) ≤ p^(-0.0005:ℝ)+A*p^(-0.0005:ℝ) :=
    add_le_add (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)) hA)
  exact (add_le_add le_rfl (h₂'.trans (mul_le_mul_of_nonneg_right h₃ hm))).trans_eq (by ring)

theorem sample_small_upper {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (G : X) (L : ℕ),
      (sp.Q j:ℝ)/2 ≤ L → (L:ℝ) ≤ 2*(sp.Q j:ℝ) → ‖G‖ ≤ rad (sp.P j) →
      lattice (sp.P j) s G → jetA ω G (cut (sp.P j)) < (sp.P j:ℝ)^(-1.147:ℝ) →
      sampleScore (sp.P j) (sp.Q j) L (axis ω r 0 (proj (cut (sp.P j)) G)) ≤ Zsharp s+ε := by
  obtain ⟨K₁,hK₁,hPhysical⟩ := band_small_physical sp reg s
  obtain ⟨K₂,hK₂,hCurv⟩ := band_small_curvature sp reg
  let A := 8*Real.pi*K₂
  let E := A+16*Profile.mass*(1+A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hδLim : Tendsto (fun j => (Zsharp s*E)*(sp.P j:ℝ)^(-0.0005:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.0005)).comp (Flow.p_top sp))
  have hφLim : Tendsto (fun j => (Profile.mass*(4*Real.pi*K₁))*(sp.P j:ℝ)^(-0.000599:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.000599)).comp (Flow.p_top sp))
  filter_upwards [hPhysical,hCurv, (tendsto_order.mp hδLim).2 (ε/2) (by positivity),
    (tendsto_order.mp hφLim).2 (ε/2) (by positivity),
    (tendsto_order.mp (jet_rad_tendsto sp)).2 _ (Shell.small_pos 2 reg.positive r)] with j hPhys hc hδL hφL hSmall
  intro G L hL₁ hL₂ hG hSupport hSmallA
  let P := sp.P j
  let Q := sp.Q j
  let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
  let N := cut P
  let u := axis ω r 0 (proj N G)
  let v := axis ω r 0 (proj H G)
  have hP : 0 < P := SparsePairs.den_pos hw _
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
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
