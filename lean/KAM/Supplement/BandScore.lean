import KAM.Supplement.BandPhysical
import KAM.Supplement.BandLargeModel
import KAM.Supplement.BandBackground

/-! Fixed physical bandwidth on the original observation cutoff. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile Filter
open scoped Topology
open Wiener (X proj)

theorem band_background_jets_of {ω γ C : ℝ} (hw : Irrational ω)
    (reg : Shell.Regime ω 2 γ C r) (den : ℕ → ℕ)
    (hTop : Tendsto (fun j : ℕ => (den j:ℝ)) atTop atTop) (hPos : ∀ j, 0 < den j)
    (hLow : ∃ K : ℝ, 0<K ∧ ∀ (j H : ℕ) (G : X), ‖G‖≤Shell.small 2 C r →
      (H:ℝ)≤(den j:ℝ)^(0.9999:ℝ) → ∀ m : ℕ, 2≤m → m≤3 →
      let Y := bandDerivative m (axis ω r 0 (proj H G))
      let ρ := (1/64:ℝ)/H
      Mem ρ Y ∧ size ρ Y≤K*(den j:ℝ)^(((m:ℝ)+4-r)/2)*‖G‖) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖≤rad (den j) →
      let P := den j
      let v := axis ω r 0 (proj ⌊(P:ℝ)^(0.98:ℝ)⌋₊ G)
      Mem 0 v ∧ Mem 0 (D v) ∧
      size 0 (D v) ≤ min (1/2) (B*rad P) ∧
      Mem 0 (D (D v)) ∧ size 0 (D (D v))≤B*(P:ℝ)^(0.495:ℝ) ∧
      Mem 0 (D (D (D v))) ∧ size 0 (D (D (D v)))≤B*(P:ℝ)^(0.995:ℝ) := by
  obtain ⟨B₁,hB₁,hB⟩ := hLow
  let B := B₁+|Shell.K 2 C r|+1
  have hBpos : 0<B := by dsimp [B]; positivity
  refine ⟨B,hBpos,?_⟩
  have hRad : Tendsto (fun j => rad (den j)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp hTop
  filter_upwards [(tendsto_order.mp hRad).2 _
    (lt_min (Shell.small_pos 2 reg.positive r) zero_lt_one)] with j hj
  intro G hG
  dsimp only
  let P := den j
  let H := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
  let v := axis ω r 0 (proj H G)
  have hP : 0<P := hPos j
  have hp : 0<(P:ℝ) := Nat.cast_pos.mpr hP
  have hp₁ : 1≤(P:ℝ) := Nat.one_le_cast.mpr hP
  have hH : 0<H := Nat.floor_pos.mpr (Real.one_le_rpow hp₁ (by norm_num))
  have hH' : (H:ℝ)≤(P:ℝ)^(0.9999:ℝ) := (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num))
  have hG' := hG.trans ((lt_min_iff.mp hj).1.le)
  have hR : 0≤rad P := by unfold rad crossoverT; positivity
  have hB₂ := hB j H G hG' hH' 2 (by norm_num) (by norm_num)
  have hB₃ := hB j H G hG' hH' 3 (by norm_num) (by norm_num)
  have hSol := finite_prefix reg hw le_rfl hH ((Wiener.proj_norm H G).trans hG') (Wiener.proj_idem H G)
  have hv := hSol.1.mem.restrict (by positivity : 0≤(1/32:ℝ)/H)
  have hd := hSol.1.deriv.restrict (by positivity : 0≤(1/32:ℝ)/H)
  have hSlope : size 0 (D v) ≤ min (1/2) (B*rad P) := by
    refine le_min (hd.2.trans (hSol.1.small.trans (by norm_num))) (hd.2.trans (hSol.2.trans ?_))
    exact mul_le_mul (show Shell.K 2 C r ≤ B by dsimp [B]; linarith only [le_abs_self (Shell.K 2 C r),hB₁])
      ((Wiener.proj_norm H G).trans hG) (norm_nonneg _) hBpos.le
  have he₂ : bandDerivative 2 v=D (D v) := by
    funext i; simp only [bandDerivative,D,Coeff.diagonal_apply]; ring
  have he₃ : bandDerivative 3 v=D (D (D v)) := by
    funext i; simp only [bandDerivative,D,Coeff.diagonal_apply]; ring
  change Mem ((1/64:ℝ)/H) (bandDerivative 2 v) ∧ size ((1/64:ℝ)/H) (bandDerivative 2 v) ≤
    B₁*(P:ℝ)^(((2:ℝ)+4-r)/2)*‖G‖ at hB₂
  change Mem ((1/64:ℝ)/H) (bandDerivative 3 v) ∧ size ((1/64:ℝ)/H) (bandDerivative 3 v) ≤
    B₁*(P:ℝ)^(((3:ℝ)+4-r)/2)*‖G‖ at hB₃
  rw [he₂,show ((2:ℝ)+4-r)/2=0.495 by norm_num [r]] at hB₂
  rw [he₃,show ((3:ℝ)+4-r)/2=0.995 by norm_num [r]] at hB₃
  have hj₂ := hB₂.1.restrict (by positivity : 0≤(1/64:ℝ)/H)
  have hj₃ := hB₃.1.restrict (by positivity : 0≤(1/64:ℝ)/H)
  have hb : B₁≤B := by dsimp [B]; linarith only [abs_nonneg (Shell.K 2 C r)]
  have hNorm := hG.trans ((lt_min_iff.mp hj).2.le)
  refine ⟨hv.1,hd.1,hSlope,hj₂.1,?_,hj₃.1,?_⟩
  · exact (hj₂.2.trans (hB₂.2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity)) hNorm (norm_nonneg _) (by positivity)))).trans_eq (mul_one _)
  · exact (hj₃.2.trans (hB₃.2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity)) hNorm (norm_nonneg _) (by positivity)))).trans_eq (mul_one _)

theorem band_background_jets {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖≤rad (sp.P j) →
      let P := sp.P j
      let v := axis ω r 0 (proj ⌊(P:ℝ)^(0.98:ℝ)⌋₊ G)
      Mem 0 v ∧ Mem 0 (D v) ∧
      size 0 (D v) ≤ min (1/2) (B*rad P) ∧
      Mem 0 (D (D v)) ∧ size 0 (D (D v))≤B*(P:ℝ)^(0.495:ℝ) ∧
      Mem 0 (D (D (D v))) ∧ size 0 (D (D (D v)))≤B*(P:ℝ)^(0.995:ℝ) :=
  band_background_jets_of hw reg sp.P (Flow.p_top sp)
    (fun _ => SparsePairs.den_pos hw _) (band_low_jet sp reg)

theorem sample_band_upper_of {ω γ C : ℝ} (hw : Irrational ω)
    (reg : Shell.Regime ω 2 γ C r) (den next : ℕ → ℕ)
    (hTop : Tendsto (fun j : ℕ => (den j:ℝ)) atTop atTop) (hPos : ∀ j, 0<den j)
    (hQPos : ∀ j, 0<next j) (hNext : ∀ j, (next j:ℝ)≤2*(den j:ℝ)^(1.72:ℝ)) (d : ℕ)
    (hEx : ∃ Cmargin K : ℝ, 0<Cmargin ∧ 0<K ∧ ∀ᶠ j in atTop, ∀ m : ℕ,
      (m:ℝ)≤((d:ℝ)+1)*den j-Cmargin*rad (den j)*den j →
      ∀ (G : X) (L : ℕ), 0<L → (L:ℝ)≤2*(next j:ℝ) → ‖G‖≤rad (den j) → band m G →
        let P := den j
        let u := axis ω r 0 G
        let v := axis ω r 0 (proj ⌊(P:ℝ)^(0.98:ℝ)⌋₊ G)
        ∃ p : Profile.Phase, degree d p ∧ (∀ i : ℤ, ‖p.seq i‖≤K*(P:ℝ)^(0.2462:ℝ)) ∧
          (let E := u-(v+conv (Newton.slope v) (phaseDisplacement P L p))
           Mem 0 E ∧ (next j:ℝ)*size 0 E≤K*(P:ℝ)^(-0.2276:ℝ)))
    (hBg : ∃ B : ℝ, 0<B ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖≤rad (den j) →
      let P := den j
      let v := axis ω r 0 (proj ⌊(P:ℝ)^(0.98:ℝ)⌋₊ G)
      Mem 0 v ∧ Mem 0 (D v) ∧
      size 0 (D v) ≤ min (1/2) (B*rad P) ∧
      Mem 0 (D (D v)) ∧ size 0 (D (D v))≤B*(P:ℝ)^(0.495:ℝ) ∧
      Mem 0 (D (D (D v))) ∧ size 0 (D (D (D v)))≤B*(P:ℝ)^(0.995:ℝ)) :
    ∃ Cmargin : ℝ, 0<Cmargin ∧ ∀ ε>0, ∀ᶠ j in atTop, ∀ m : ℕ,
      (m:ℝ)≤((d:ℝ)+1)*den j-Cmargin*rad (den j)*den j →
      ∀ (G : X) (L : ℕ), (next j:ℝ)/2≤L → (L:ℝ)≤2*(next j:ℝ) →
        ‖G‖≤rad (den j) → band m G → proj (cut (den j)) G=G →
        sampleScore (den j) (next j) L (axis ω r 0 G)≤Zd d+ε := by
  obtain ⟨A,K,hA,hK,hPhysical⟩ := hEx
  obtain ⟨B,hB,hJets⟩ := hBg
  refine ⟨A,hA,?_⟩
  intro ε hε
  let e := ε/(12*(1+Profile.mass))
  have he : 0<e := by dsimp [e]; positivity [Profile.mass_nonneg]
  have heM : Profile.mass*e≤ε/12 := by
    dsimp [e]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity [Profile.mass_nonneg])).mpr
    nlinarith
  obtain ⟨U,hU,hLarge⟩ := band_large_model d he
  obtain ⟨I,hI⟩ := band_weight_cut (show 0<ε/6 by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 (2*(U^2+U)/e))
  have hJ₀ : 0<J := by exact_mod_cast (zero_lt_one.trans_le ((le_max_left _ _).trans hJ.le))
  have hPhaseTail : 2*(U^2+U)/(J:ℝ)≤e := by
    have h := (le_max_right _ _).trans hJ.le
    have h' := (div_le_iff₀ he).mp h
    apply (div_le_iff₀ (Nat.cast_pos.mpr hJ₀)).mpr
    simpa only [mul_comm e] using h'
  let V := I.biUnion (fun l => (Wiener.indices J).image (fun n => l-n))
  let η := ε/(6*(1+Zd d))
  have hZ : 0≤Zd d := (weight_nonneg 1).trans (W_le_Zd d)
  have hη : 0<η := by dsimp [η]; positivity
  have hηZ : η*Zd d≤ε/6 := by
    dsimp [η]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hMass := band_background_mass_of hw reg den next hTop hPos hNext V hη
  let KC := (2*(d:ℝ)+1)*bandPhaseWeight d*K
  have hKC : 0<KC := by dsimp [KC]; positivity [band_phaseWeight_pos d]
  have hErr := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.2276)).comp
    hTop).const_mul (Profile.mass*(4*Real.pi*K))).eventually
      (gt_mem_nhds (show (Profile.mass*(4*Real.pi*K))*0<ε/3 by simpa using (show 0<ε/3 by positivity)))
  have hRad : Tendsto (fun j => rad (den j)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp hTop
  have hBound := (hRad.const_mul (B*U)).eventually
    (gt_mem_nhds (show B*U*0<e by simpa using he))
  have hTaylor₁ := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.285)).comp
    hTop).const_mul (8*Real.pi*B)).eventually
    (gt_mem_nhds (show (8*Real.pi*B)*0<e by simpa using he))
  have hTaylor₂ := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.2588)).comp
    hTop).const_mul (KC*B)).eventually
    (gt_mem_nhds (show (KC*B)*0<e by simpa using he))
  filter_upwards [hPhysical,hJets,hMass,hErr,hBound,hTaylor₁,hTaylor₂] with j hPhys hJet hMass
    hErr hBound hTaylor₁ hTaylor₂
  intro m hm G L hL₁ hL₂ hG hBand hProj
  let P := den j
  let Q := next j
  let v := axis ω r 0 (proj ⌊(P:ℝ)^(0.98:ℝ)⌋₊ G)
  let u := axis ω r 0 G
  have hP : 0<P := hPos j
  have hp : 0<(P:ℝ) := Nat.cast_pos.mpr hP
  have hQ : 0<(Q:ℝ) := Nat.cast_pos.mpr (hQPos j)
  have hL : 0<L := by exact_mod_cast ((by positivity : 0<(Q:ℝ)/2).trans_le hL₁)
  obtain ⟨p,hpd,hpRows,hPE⟩ := hPhys m hm G L hL hL₂ hG hBand
  obtain ⟨hv,hvd,hvB,hvdd,hvB₂,hvddd,hvB₃⟩ := hJet G hG
  let M := v+conv (Newton.slope v) (phaseDisplacement P L p)
  have hMr : RealSeq M := (Jet.unpack_real _ _).2.plus
    ((unit_real.plus (Jet.unpack_real _ _).2.differentiated).times (phaseDisplacement_real P L p))
  have hM0 : Mem 0 M :=
    (hv.add ((mem_slope hvd).product (band_phase_displacement_mem P d L p hpd) le_rfl).1).1
  change Mem 0 (u-M) ∧ (Q:ℝ)*size 0 (u-M)≤K*(P:ℝ)^(-0.2276:ℝ) at hPE
  change Profile.mass*(4*Real.pi*K)*(P:ℝ)^(-0.2276:ℝ)<ε/3 at hErr
  have hu0 : Mem 0 u := by simpa only [sub_add_cancel] using (hPE.1.add hM0).1
  have hur : RealSeq u := (Jet.unpack_real _ _).2
  have hvr : RealSeq v := (Jet.unpack_real _ _).2
  have hApprox := band_sample_perturb hu0 hM0 hur hMr P Q L
  have hCharged : Profile.mass*(2*Real.pi*L*size 0 (u-M))≤ε/3 := by
    change (L:ℝ)≤2*(Q:ℝ) at hL₂
    calc
      _ = (Profile.mass*(2*Real.pi))*((L:ℝ)*size 0 (u-M)) := by ring
      _ ≤ (Profile.mass*(2*Real.pi))*((2*(Q:ℝ))*size 0 (u-M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL₂ (size_nonneg 0 (u-M)))
          (mul_nonneg Profile.mass_nonneg (by positivity))
      _ = (Profile.mass*(4*Real.pi))*((Q:ℝ)*size 0 (u-M)) := by ring
      _ ≤ (Profile.mass*(4*Real.pi))*(K*(P:ℝ)^(-0.2276:ℝ)) :=
        mul_le_mul_of_nonneg_left hPE.2 (mul_nonneg Profile.mass_nonneg (by positivity))
      _ = Profile.mass*(4*Real.pi*K)*(P:ℝ)^(-0.2276:ℝ) := by ring
      _ ≤ ε/3 := hErr.le
  have hScore : sampleScore P Q L M ≤ Zd d+2*ε/3 := by
    by_cases hPC : p.cost≤U
    · have h : sampleScore P Q L M ≤ (1+η)*Zd d+
          Profile.mass*(size 0 (D v)*p.cost+2*(p.cost^2+p.cost)/J)+
            (Profile.mass-∑ i ∈ I, w i) :=
        band_bounded_transfer hv hvd hvr hP Q hL hJ₀ hpd I (hMass G L hL hL₂ hG)
      have hSlope : size 0 (D v)*p.cost≤e := by
        refine (mul_le_mul ((min_le_right _ _).trans' hvB) hPC p.cost_nonneg
          (by unfold rad crossoverT; positivity)).trans ?_
        exact (show (B*rad P)*U=(B*U)*rad P by ring).trans_le hBound.le
      have hTail : 2*(p.cost^2+p.cost)/(J:ℝ)≤e :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (pow_le_pow_left₀ p.cost_nonneg hPC 2) hPC) (by norm_num))
          (Nat.cast_nonneg J)).trans hPhaseTail
      have hCosts := mul_le_mul_of_nonneg_left (add_le_add hSlope hTail) mass_nonneg
      exact h.trans (by nlinarith only [hηZ,hCosts,heM,hI,hε])
    · have hSize := band_phase_cost hpd (show 0≤K*(P:ℝ)^(0.2462:ℝ) by positivity) hpRows
      have hCost : p.cost≤KC*(P:ℝ)^(0.2462:ℝ) := hSize.trans_eq (by dsimp [KC]; ring)
      have hL' : (L:ℝ)≤4*(P:ℝ)^(1.72:ℝ) := by linarith only [hL₂,hNext j]
      have hTaylor := band_carrier_Taylor_powers hp
      have hE₁ : 2*Real.pi*(L:ℝ)*size 0 (D (D (D v)))/(P:ℝ)^3≤e := by
        refine (div_le_div_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hL' (by positivity)) hvB₃ (size_nonneg _ _) (by positivity))
          (by positivity)).trans ?_
        rw [show 2*Real.pi*(4*(P:ℝ)^(1.72:ℝ))*(B*(P:ℝ)^(0.995:ℝ))/(P:ℝ)^3 =
          (8*Real.pi*B)*((P:ℝ)^(1.72:ℝ)*(P:ℝ)^(0.995:ℝ)/(P:ℝ)^3) by ring,hTaylor.2]
        exact hTaylor₁.le
      have hE₂ : p.cost*size 0 (D (D v))/(P:ℝ)≤e := by
        refine (div_le_div_of_nonneg_right (mul_le_mul hCost hvB₂ (size_nonneg _ _) (by positivity))
          hp.le).trans ?_
        rw [show KC*(P:ℝ)^(0.2462:ℝ)*(B*(P:ℝ)^(0.495:ℝ))/(P:ℝ) =
          (KC*B)*((P:ℝ)^(0.2462:ℝ)*(P:ℝ)^(0.495:ℝ)/(P:ℝ)) by ring,hTaylor.1]
        exact hTaylor₂.le
      have hRow (i : ℤ) : ‖carrier (L:ℤ) M i‖≤3*e :=
        (hLarge p hpd (le_of_lt (lt_of_not_ge hPC)) hP hL v hvr hv hvd hvdd hvddd
          (hvB.trans (min_le_left _ _)) i).trans (by linarith only [hE₁,hE₂])
      have hSum := (band_sample_summable hM0 hMr P Q L).tsum_le_tsum
        (fun j => mul_le_mul_of_nonneg_left (hRow ((Q:ℤ)+j*(P:ℤ))) (weight_nonneg j))
        (weight_summable.mul_right (3*e))
      rw [tsum_mul_right] at hSum
      change sampleScore P Q L M≤Profile.mass*(3*e) at hSum
      exact hSum.trans (by nlinarith only [heM,hZ,hε])
  exact hApprox.trans (by linarith only [hScore,hCharged])

theorem sample_band_upper {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (d : ℕ) :
    ∃ Cmargin : ℝ, 0<Cmargin ∧ ∀ ε>0, ∀ᶠ j in atTop, ∀ m : ℕ,
      (m:ℝ)≤((d:ℝ)+1)*sp.P j-Cmargin*rad (sp.P j)*sp.P j →
      ∀ (G : X) (L : ℕ), (sp.Q j:ℝ)/2≤L → (L:ℝ)≤2*(sp.Q j:ℝ) →
        ‖G‖≤rad (sp.P j) → band m G → proj (cut (sp.P j)) G=G →
        sampleScore (sp.P j) (sp.Q j) L (axis ω r 0 G)≤Zd d+ε :=
  sample_band_upper_of hw reg sp.P sp.Q (Flow.p_top sp)
    (fun _ => SparsePairs.den_pos hw _) (fun _ => SparsePairs.den_pos hw _)
    (fun j => (sp.Q_bounds j).2) d (band_physical sp reg d) (band_background_jets sp reg)

end KAM.Supplement
