import KAM.Supplement.BandInverse
import KAM.Supplement.BandLowJets
import KAM.Supplement.BandExponent

/-! Original scales for fixed physical bandwidth, including the effect
of natural cutoffs and the strip nesting. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III Filter
open scoped Topology
open Wiener (X proj)

theorem band_proj_of_band {m : ℕ} {G : X} (hG : band m G) : proj m G=G := by
  apply Subtype.ext
  apply lp.ext
  funext i
  rw [Wiener.proj_apply]
  split
  next => rfl
  next h => exact (hG i (Nat.lt_of_not_ge h)).symm

theorem band_eventual_sizes_of (den next : ℕ → ℕ)
    (hTop : Tendsto (fun j : ℕ => (den j:ℝ)) atTop atTop)
    (hPos : ∀ j, 0 < den j) (hNext : ∀ j, (den j:ℝ)^(1.72:ℝ)/2 ≤ next j) (d : ℕ) :
    ∀ᶠ j in atTop, (16*(d+1)*(den j:ℝ)) ≤ 2*(next j:ℝ) ∧
      (den j:ℝ) ≤ High.M (next j) := by
  have hPow₁ := ((tendsto_rpow_atTop (by norm_num : 0 < (0.72:ℝ))).comp
    hTop).eventually (eventually_ge_atTop (16*((d:ℝ)+1)))
  have hPow₂ := ((tendsto_rpow_atTop (by norm_num : 0 < (0.2212:ℝ))).comp
    hTop).eventually (eventually_ge_atTop ((2:ℝ)^(0.71:ℝ)))
  filter_upwards [hPow₁,hPow₂] with j h₁ h₂
  let P : ℝ := den j
  let Q : ℝ := next j
  change (2:ℝ)^(0.71:ℝ) ≤ P^(0.2212:ℝ) at h₂
  have hP : 0 < P := Nat.cast_pos.mpr (hPos j)
  have hQ := hNext j
  constructor
  · calc
      _ ≤ P^(0.72:ℝ)*P := mul_le_mul_of_nonneg_right h₁ hP.le
      _ = P^(1.72:ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one P]
        rw [← Real.rpow_add hP]; norm_num
      _ ≤ 2*Q := by linarith
  · change P ≤ Q^(0.71:ℝ)
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hQ (by norm_num))
    rw [Real.div_rpow (by positivity) (by norm_num),← Real.rpow_mul hP.le]
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left h₂ hP.le).trans_eq ?_
    conv_lhs => arg 1; rw [← Real.rpow_one P]
    rw [← Real.rpow_add hP]
    norm_num

theorem band_eventual_sizes {ω : ℝ} {hw : Irrational ω} (sp : SparsePairs hw) (d : ℕ) :
    ∀ᶠ j in atTop, (16*(d+1)*(sp.P j:ℝ)) ≤ 2*(sp.Q j:ℝ) ∧
      (sp.P j:ℝ) ≤ High.M (sp.Q j) :=
  band_eventual_sizes_of sp.P sp.Q (Flow.p_top sp) (fun _ => SparsePairs.den_pos hw _)
    (fun j => (sp.Q_bounds j).1) d

theorem band_base_sizes {P : ℕ} (hP : 0 < P) (d : ℕ) :
    let H := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
    let S := 16*(d+1)*P
    let σ := (1/512:ℝ)/S
    let ρ := (1/64:ℝ)/H
    let c := 1/(8192*((d:ℝ)+1))
    0 < H ∧ H ≤ P ∧ 0 < S ∧ 0 < σ ∧ 8*σ < ρ ∧ ρ ≤ 1 ∧
      8*σ ≤ 1/(S:ℝ) ∧ σ=c/(P:ℝ) ∧
      (P:ℝ)^(0.02:ℝ)/128 ≤ (ρ-3*σ)*(P:ℝ) := by
  let H := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
  let S := 16*(d+1)*P
  let σ := (1/512:ℝ)/S
  let ρ := (1/64:ℝ)/H
  let c := 1/(8192*((d:ℝ)+1))
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have hp₁ : 1 ≤ (P:ℝ) := Nat.one_le_cast.mpr hP
  have Hpos : 0 < H := by
    have h := Real.one_le_rpow hp₁ (by norm_num : 0 ≤ (0.98:ℝ))
    exact Nat.floor_pos.mpr h
  have Hle : H ≤ P := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine (Nat.floor_le (by positivity)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (0.98:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hH : 0 < (H:ℝ) := Nat.cast_pos.mpr Hpos
  have hH₁ : 1 ≤ (H:ℝ) := Nat.one_le_cast.mpr Hpos
  have hHP : (H:ℝ) ≤ P := Nat.cast_le.mpr Hle
  have Spos : 0 < S := by dsimp [S]; positivity
  have hS : 0 < (S:ℝ) := Nat.cast_pos.mpr Spos
  have hHS : (H:ℝ) ≤ (S:ℝ)/2 := by
    refine hHP.trans ?_
    dsimp [S]
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg d) hp.le]
  have hσ : 0 < σ := div_pos (by norm_num) hS
  have hSep : 8*σ < ρ := by
    dsimp [σ,ρ]
    rw [← mul_div_assoc]
    apply (div_lt_div_iff₀ hS hH).mpr
    nlinarith only [hHS,hS]
  have hρ : ρ ≤ 1 := (div_le_iff₀ hH).mpr (by linarith)
  have hρS : 8*σ ≤ 1/(S:ℝ) := by
    dsimp [σ]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) hS.le
  have hC : σ=c/(P:ℝ) := by
    dsimp [σ,c,S]
    push_cast
    have hd : (d:ℝ)+1≠0 := by positivity
    field_simp [hp.ne',hd]
    ring
  have hLower : (P:ℝ)^(0.02:ℝ)/128 ≤ (ρ-3*σ)*(P:ℝ) := by
    have hhalf : ρ/2 ≤ ρ-3*σ := by linarith only [hσ,hSep]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hhalf hp.le)
    have hM : (H:ℝ) ≤ (P:ℝ)^(0.98:ℝ) := Nat.floor_le (by positivity)
    have he : (P:ℝ)^(0.02:ℝ)*(P:ℝ)^(0.98:ℝ) = (P:ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    dsimp [ρ]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<128)).mpr
    have hh := mul_le_mul_of_nonneg_left hM (Real.rpow_pos_of_pos hp (0.02:ℝ)).le
    rw [he] at hh
    have hEq : ((1/64:ℝ)/(H:ℝ)/2)*(P:ℝ)*128 = (P:ℝ)/(H:ℝ) := by
      field_simp
      ring
    rw [hEq]
    exact (le_div_iff₀ hH).mpr hh
  exact ⟨Hpos,Hle,Spos,hσ,hSep,hρ,hρS,hC,hLower⟩

theorem band_exp_power {P : ℝ} (hP : 0 < P) {c : ℝ} (hc : 0 < c) :
    Real.exp (-(c*P^(0.02:ℝ))) ≤ ((50:ℝ)^50/c^50)*P^(-1:ℝ) := by
  have h := power_exp (a := (50:ℝ)) (by norm_num)
    (mul_nonneg hc.le (Real.rpow_pos_of_pos hP (0.02:ℝ)).le)
  have hI : Real.exp (-(c*P^(0.02:ℝ))) ≤ (50:ℝ)^50/(c*P^(0.02:ℝ))^50 := by
    rw [Real.exp_neg]
    apply (le_div_iff₀ (by positivity)).mpr
    apply (inv_mul_le_iff₀ (Real.exp_pos _)).mpr
    simpa only [← Real.rpow_natCast _ 50,Nat.cast_ofNat,mul_comm] using h
  refine hI.trans_eq ?_
  rw [mul_pow,← Real.rpow_natCast (P^(0.02:ℝ)) 50,← Real.rpow_mul hP.le,Real.rpow_neg hP.le]
  norm_num
  ring

end KAM.Supplement
