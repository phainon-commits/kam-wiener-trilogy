import KAM.Supplement.BandThinMass
import KAM.Supplement.BandBounded
import KAM.Supplement.BandLowJets

/-! Uniform mass of every fixed finite family of background rows, even
when the carrier sweeps through many lattice sites. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile Filter
open scoped Topology
open Wiener (X proj)

theorem bandCut_mem (u : Seq) (ρ : ℝ) (D : ℕ) : Mem ρ (bandCut D u) := by
  apply summable_of_ne_finset_zero (s := Wiener.indices D)
  intro i hi
  rw [Strip.mass,bandCut_support _ (lt_of_not_ge fun h => hi ((Wiener.mem_indices _ _).mpr h)),norm_zero,mul_zero]

theorem bandCut_second (u : Seq) (D₀ : ℕ) :
    bandCut D₀ (D (D (bandCut D₀ u))) = D (D (bandCut D₀ u)) := by
  funext i
  by_cases hi : i.natAbs ≤ D₀ <;> simp [bandCut,D,Coeff.diagonal_apply,hi]

theorem bandCut_diff_mem (u : Seq) (ρ : ℝ) (D₀ a : ℕ) :
    Mem ρ (bandDerivative a (bandCut D₀ u)) := by
  apply summable_of_ne_finset_zero (s := Wiener.indices D₀)
  intro i hi
  rw [Strip.mass,bandDerivative,Coeff.diagonal_apply,
    bandCut_support _ (lt_of_not_ge fun h => hi ((Wiener.mem_indices _ _).mpr h)),mul_zero,norm_zero,mul_zero]

theorem band_background_mass_of {ω γ C : ℝ} (hw : Irrational ω)
    (reg : Shell.Regime ω 2 γ C r) (den next : ℕ → ℕ)
    (hTop : Tendsto (fun j : ℕ => (den j:ℝ)) atTop atTop) (hPos : ∀ j, 0 < den j)
    (hNext : ∀ j, (next j:ℝ)≤2*(den j:ℝ)^(1.72:ℝ)) (V : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (G : X) (L : ℕ), 0 < L → (L:ℝ) ≤ 2*(next j:ℝ) →
      ‖G‖ ≤ rad (den j) →
      let P := den j
      let u := axis ω r 0 (proj ⌊(P:ℝ)^(0.98:ℝ)⌋₊ G)
      (∑ i ∈ V, ‖carrier (L:ℤ) u ((next j:ℤ)+i*(P:ℤ))‖) ≤ 1+ε := by
  let b := 2*Real.pi/64
  have hb : 0 < b := by dsimp [b]; positivity
  have hTailLim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 172 b hb).comp
    ((tendsto_rpow_atTop (by norm_num : 0 < (0.01:ℝ))).comp hTop)).const_mul
      (V.card*Real.pi/2)
  have hMassLim₁ := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp
    hTop).const_mul (16*Profile.mass))
  have hMassLim₂ := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.005)).comp
    hTop).const_mul (3*V.card*Real.pi))
  have h₁ := hTailLim.eventually (gt_mem_nhds (show (V.card*Real.pi/2)*0<ε/3 by simpa using
    (show 0<ε/3 by positivity)))
  have h₂ := hMassLim₁.eventually (gt_mem_nhds (show (16*Profile.mass)*0<ε/3 by simpa using
    (show 0<ε/3 by positivity)))
  have h₃ := hMassLim₂.eventually (gt_mem_nhds (show (3*V.card*Real.pi)*0<ε/3 by simpa using
    (show 0<ε/3 by positivity)))
  have hFloor := ((tendsto_rpow_atTop (by norm_num : 0 < (0.99:ℝ))).comp
    hTop).eventually (eventually_ge_atTop (2:ℝ))
  have hRad : Tendsto (fun j => rad (den j)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp hTop
  filter_upwards [h₁,h₂,h₃,hFloor,(tendsto_order.mp hRad).2 _ (Shell.small_pos 2 reg.positive r)]
    with j htail hf₁ hf₂ hF hSmall
  intro G L hL hLQ hG
  dsimp only
  let P := den j
  let H := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
  let N := ⌊(P:ℝ)^(0.99:ℝ)⌋₊
  let u := axis ω r 0 (proj H G)
  let v := bandCut N u
  let δ := (P:ℝ)^(0.995:ℝ)
  let ρ := (1/32:ℝ)/H
  have hP : 0 < P := hPos j
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have hp₁ : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hP
  have hH : 0 < H := Nat.floor_pos.mpr (Real.one_le_rpow hp₁ (by norm_num))
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hsol := (finite_prefix reg hw le_rfl hH
    ((Wiener.proj_norm H G).trans (hG.trans hSmall.le)) (Wiener.proj_idem H G)).1
  have hu := (hsol.mem.restrict hρ).1
  have h2 : bandDerivative 2 v=D (D v) := by
    funext i
    simp only [bandDerivative,D,Coeff.diagonal_apply]
    ring
  have hdd : Mem 0 (D (D v)) := h2 ▸ bandCut_diff_mem u 0 N 2
  have hd : Mem 0 (D v) := by simpa only [bandDerivative,pow_one,D] using bandCut_diff_mem u 0 N 1
  have hv := bandCut_mem u 0 N
  have hur : RealSeq u := (Jet.unpack_real _ _).2
  have hvr : RealSeq v := bandCut_real hur N
  have hTrunc := bandCut_tail hsol.mem hρ N
  have hTail : size 0 (u-v) ≤ Real.exp (-b*(P:ℝ)^(0.01:ℝ))/16 := by
    have hN : (P:ℝ)^(0.99:ℝ)/2 ≤ (N:ℝ) := by
      have h := Nat.lt_floor_add_one ((P:ℝ)^(0.99:ℝ))
      change (P:ℝ)^(0.99:ℝ) < (N:ℝ)+1 at h
      change (2:ℝ) ≤ (P:ℝ)^(0.99:ℝ) at hF
      linarith only [h,hF]
    have hH' : (H:ℝ) ≤ (P:ℝ)^(0.98:ℝ) := Nat.floor_le (by positivity)
    have hNum : (P:ℝ)^(0.01:ℝ)*(H:ℝ) ≤ 2*(N:ℝ) := by
      refine (mul_le_mul_of_nonneg_left hH' (by positivity)).trans ?_
      rw [← Real.rpow_add hp,show (0.01:ℝ)+0.98=0.99 by norm_num]
      linarith only [hN]
    have hExp : Real.exp (-2*Real.pi*ρ*N) ≤ Real.exp (-b*(P:ℝ)^(0.01:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have t := (div_le_div_of_nonneg_right hNum (Nat.cast_nonneg H))
      have he : (P:ℝ)^(0.01:ℝ)*(H:ℝ)/(H:ℝ) = (P:ℝ)^(0.01:ℝ) := by
        field_simp [Nat.cast_ne_zero.mpr hH.ne']
      rw [he] at t
      calc
        -2*Real.pi*ρ*(N:ℝ) = -(b*(2*(N:ℝ)/(H:ℝ))) := by dsimp [ρ,b]; ring
        _ ≤ -b*(P:ℝ)^(0.01:ℝ) := by
          simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left t hb.le)
    have hU := (norm_by_derivative hsol.deriv hsol.normalized).trans hsol.small
    change size ρ u ≤ (1:ℝ)/16 at hU
    have ht : size 0 (u-v) ≤ Real.exp (-2*Real.pi*ρ*N)*size ρ u := by
      simpa only [sub_zero] using hTrunc.2
    exact (ht.trans (mul_le_mul hExp hU (size_nonneg _ _) (Real.exp_pos _).le)).trans_eq (by ring)
  have hRow (i : ℤ) :
      ‖carrier (L:ℤ) u ((next j:ℤ)+i*(P:ℤ))‖ ≤
        ‖carrier (L:ℤ) v ((next j:ℤ)+i*(P:ℤ))‖+2*Real.pi*L*size 0 (u-v) := by
    have h := (le_abs_self _).trans
      (KAM.III.History.Loud.carrier_row_distance hu hv hur hvr L ((next j:ℤ)+i*(P:ℤ)))
    linarith
  have hRows := Finset.sum_le_sum (s := V) fun i _ => hRow i
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hRows
  have hTrig := band_trig_carrier_mass hv hvr hd hdd (bandCut_second u N) hP (next j) hL
    (show 0<δ by dsimp [δ]; positivity) V
  have hTerm₁ : δ^2*(16*Profile.mass)/(2*Real.pi*(P:ℝ))^2 < ε/3 := by
    have hPi : 1 ≤ 2*Real.pi := by linarith only [Real.two_le_pi]
    have hDiv := pow_le_pow_left₀ hp.le (le_mul_of_one_le_left hp.le hPi) 2
    refine (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) mass_nonneg))
      (sq_pos_of_pos hp) hDiv).trans_lt ?_
    dsimp [δ]
    rw [← Real.rpow_two ((P:ℝ)^(0.995:ℝ)),← Real.rpow_mul hp.le,
      mul_comm _ (16*Profile.mass),mul_div_assoc,← Real.rpow_two (P:ℝ),← Real.rpow_sub hp,
      show (0.995:ℝ)*2-2 = -0.01 by norm_num]
    exact hf₁
  have hTerm₂ : (V.card:ℝ)*(2*(N:ℝ)+1)*(Real.pi/δ)<ε/3 := by
    have hN : (N:ℝ) ≤ (P:ℝ)^(0.99:ℝ) := Nat.floor_le (by positivity)
    have hN₁ : 1≤(P:ℝ)^(0.99:ℝ) := Real.one_le_rpow hp₁ (by norm_num)
    have h := mul_le_mul_of_nonneg_left
      (show 2*(N:ℝ)+1 ≤ 3*(P:ℝ)^(0.99:ℝ) by linarith only [hN,hN₁])
      (Nat.cast_nonneg V.card)
    refine (mul_le_mul_of_nonneg_right h (show 0≤Real.pi/δ by dsimp [δ]; positivity)).trans_lt ?_
    change 3*(V.card:ℝ)*Real.pi*(P:ℝ)^(-0.005:ℝ) < ε/3 at hf₂
    calc
      (V.card:ℝ)*(3*(P:ℝ)^(0.99:ℝ))*(Real.pi/δ) =
          (3*V.card*Real.pi)*((P:ℝ)^(0.99:ℝ)/(P:ℝ)^(0.995:ℝ)) := by dsimp [δ]; ring
      _ = (3*V.card*Real.pi)*(P:ℝ)^(-0.005:ℝ) := by
        rw [← Real.rpow_sub hp, show (0.99:ℝ)-0.995 = -0.005 by norm_num]
      _ < ε/3 := hf₂
  have hTerm₃ : (V.card:ℝ)*(2*Real.pi*L*size 0 (u-v))<ε/3 := by
    have hLL : (L:ℝ)≤4*(P:ℝ)^(1.72:ℝ) := by linarith only [hLQ,hNext j]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left hLL (show 0≤2*Real.pi by positivity)) hTail
      (size_nonneg _ _) (by positivity)) (Nat.cast_nonneg V.card)
    refine hh.trans_lt ?_
    change (V.card*Real.pi/2)*(((P:ℝ)^(0.01:ℝ))^(172:ℝ)*Real.exp (-b*(P:ℝ)^(0.01:ℝ))) < ε/3 at htail
    rw [← Real.rpow_mul hp.le,show (0.01:ℝ)*172=1.72 by norm_num] at htail
    calc
      (V.card:ℝ)*(2*Real.pi*(4*(P:ℝ)^(1.72:ℝ))*(Real.exp (-b*(P:ℝ)^(0.01:ℝ))/16)) =
          ((V.card:ℝ)*Real.pi/2)*((P:ℝ)^(1.72:ℝ)*Real.exp (-b*(P:ℝ)^(0.01:ℝ))) := by ring
      _ < _ := htail
  refine (hRows.trans (add_le_add hTrig le_rfl)).trans ?_
  linarith only [hTerm₁,hTerm₂,hTerm₃]

theorem band_background_mass {ω C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (V : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (G : X) (L : ℕ), 0 < L → (L:ℝ) ≤ 2*(sp.Q j:ℝ) →
      ‖G‖ ≤ rad (sp.P j) →
      let P := sp.P j
      let u := axis ω r 0 (proj ⌊(P:ℝ)^(0.98:ℝ)⌋₊ G)
      (∑ i ∈ V, ‖carrier (L:ℤ) u ((sp.Q j:ℤ)+i*(P:ℤ))‖) ≤ 1+ε :=
  band_background_mass_of hw reg sp.P sp.Q (Flow.p_top sp)
    (fun _ => SparsePairs.den_pos hw _) (fun j => (sp.Q_bounds j).2) V hε

end KAM.Supplement
