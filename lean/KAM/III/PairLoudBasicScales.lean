import KAM.III.PairLoudReturns

noncomputable section
namespace KAM.III.History
open KAM.I Loud LoudPhase Filter

theorem Block.P_le_twice_square (b : Block) : (b.P.curr:ℝ) ≤ 2*(b.U.curr:ℝ)^2 := by
  have hV : b.U.prev ≤ b.U.curr := b.U_valid.2
  have hU : 0 < b.U.curr := b.U_valid.1.trans_le hV
  exact_mod_cast (show b.U.curr*b.U.curr+b.U.prev ≤ 2*b.U.curr^2 by
    rw [pow_two]
    have h := Nat.le_mul_of_pos_left b.U.curr hU
    omega)

theorem Block.carrier_power_bounds (b : Block) :
    (b.U.curr:ℝ)^lengthPower/2 ≤ b.k ∧ (b.k:ℝ) ≤ 2*(2:ℝ)^alpha*(b.U.curr:ℝ)^lengthPower := by
  have hU : 0 < (b.U.curr:ℝ) := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have H := regrade_power (v := (b.P.curr:ℝ)) (e := 2) hU (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2)
    (by simpa only [Real.rpow_two,one_mul] using b.P_ge_square)
    (by simpa only [Real.rpow_two] using b.P_le_twice_square)
    (by norm_num [alpha] : 0 ≤ alpha)
  rw [Real.one_rpow,one_mul,show (2:ℝ)*alpha=lengthPower by unfold lengthPower l₀; ring] at H
  exact ⟨(div_le_div_of_nonneg_right H.1 (by norm_num)).trans b.k_bounds.1,
    b.k_bounds.2.trans ((mul_le_mul_of_nonneg_left H.2 (by norm_num)).trans_eq (by ring))⟩

theorem Block.center_basic_bounds (b : Block) (hq : b.loud=true) (A : ℝ) (hA : 1 ≤ A) :
    let U : ℝ := b.U.curr
    let d := b.loudCenters hq A
    A/2*U^(χ-1) ≤ d.ratio ∧ d.ratio ≤ 3*A*U^(χ-1) ∧
    0 < d.c ∧ d.c ≤ 4*(2:ℝ)^mu*U^(mu-1) := by
  dsimp only
  let d := b.loudCenters hq A
  let U : ℝ := b.U.curr
  have hU : 0 < U := Nat.cast_pos.mpr (b.U_valid.1.trans_le b.U_valid.2)
  have hH : 1 ≤ d.H := by
    change (1:ℤ) ≤ Int.ofNat (chooseH A U)
    apply Int.ofNat_le.mpr
    have hU₁ : 1 ≤ U := Nat.one_le_cast.mpr (b.U_valid.1.trans_le b.U_valid.2)
    exact Nat.one_le_iff_ne_zero.mpr (fun h0 => by
      have hh := (chooseH_bounds hA hU₁).1
      rw [h0,Nat.cast_zero] at hh
      exact (not_le_of_gt (by positivity : 0 < A*U^χ)) hh)
  have hV : d.V ≤ d.U := Int.ofNat_le.mpr b.U_valid.2
  obtain ⟨hM,hM'⟩ := d.M_scale hA hV rfl
  have hhh := b.loudCenters_h hq A
  obtain ⟨hc,hc'⟩ := d.c_scale hH hV hhh.1 hhh.2
  have hP : 0 < (d.P:ℝ) := by exact_mod_cast d.Ppos
  have hP₀ : U^2 ≤ d.P := by
    rw [b.loudCenters_P hq A]
    exact b.P_ge_square
  have hP₁ : (d.P:ℝ) ≤ 2*U^2 := by
    rw [b.loudCenters_P hq A]
    exact b.P_le_twice_square
  have hexp : U^(1+χ) = U^(χ-1)*U^2 := by
    rw [← Real.rpow_two,← Real.rpow_add hU]
    congr 1
    ring
  change A*U^(1+χ) ≤ (d.M:ℝ) at hM
  change (d.M:ℝ) ≤ 3*A*U^(1+χ) at hM'
  rw [hexp] at hM hM'
  have hm : 0 < (d.m:ℝ) := by exact_mod_cast d.mpos
  refine ⟨?_,?_,(div_pos hm (by positivity)).trans_le hc,?_⟩
  · apply (le_div_iff₀ hP).mpr
    calc
      _ ≤ (A/2*U^(χ-1))*(2*U^2) :=
        mul_le_mul_of_nonneg_left hP₁ (by positivity)
      _ = A*(U^(χ-1)*U^2) := by ring
      _ ≤ _ := hM
  · apply (div_le_iff₀ hP).mpr
    calc
      _ ≤ 3*A*(U^(χ-1)*U^2) := hM'
      _ = (3*A*U^(χ-1))*U^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP₀ (by positivity)
  · refine hc'.trans ?_
    have H := mul_le_mul_of_nonneg_left (Loud.Block.loud_m_bounds b hq).2 (show (0:ℝ)≤2 by norm_num)
    apply (div_le_iff₀ hU).mpr
    have hpow : U^(mu-1)*U=U^mu := by
      calc
        _ = U^(mu-1)*U^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hU,sub_add_cancel]
    change 2*(d.m:ℝ) ≤ (4*(2:ℝ)^mu*U^(mu-1))*U
    calc
      _ ≤ 2*(2*(2:ℝ)^mu*U^mu) := H
      _ = _ := by rw [show 4*(2:ℝ)^mu*U^(mu-1)*U=4*(2:ℝ)^mu*(U^(mu-1)*U) by ring,hpow]; ring

end KAM.III.History
