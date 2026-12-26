import KAM.III.PairCubicCutoff
import KAM.II.FixedBlock

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.II Filter

theorem Block.block_gain_pow (b : Block) {x : ℝ}
    (hx₁ : kStar b.P.curr/2 ≤ x) :
    gain r b.P.curr b.Q.curr x ≤ 4*(1/2:ℝ)^(-r-2)*(b.P.curr:ℝ)^((1.72:ℝ)*(2-r)) := by
  let p := (b.P.curr:ℝ)
  let q := (b.Q.curr:ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hq : 0 < q := Nat.cast_pos.mpr (b.Q_valid.1.trans_le b.Q_valid.2)
  have hK := kStar_pos hp
  change kStar p/2 ≤ x at hx₁
  have hx : 0 < x := (show 0 < kStar p/2 by positivity).trans_le hx₁
  have hg := Real.rpow_le_rpow_of_nonpos (show 0 < kStar p/2 by positivity) hx₁
    (by norm_num [r] : -r-2≤0)
  change gain r p q x ≤ _
  unfold gain
  calc
    _ ≤ (p*(2*p^(1.72:ℝ)))^2*(kStar p/2)^(-r-2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left b.Q_bounds.2 hp.le) 2) hg (by positivity) (by positivity)
    _ = _ := by
      have hmul : (kStar p/2)^(-r-2) = (1/2:ℝ)^(-r-2)*p^(alpha*(-r-2)) := by
        rw [show kStar p/2=(1/2:ℝ)*kStar p by ring,
          Real.mul_rpow (by norm_num) hK.le]
        unfold kStar
        rw [← Real.rpow_mul hp.le]
      rw [hmul,show (p*(2*p^(1.72:ℝ)))^2=4*p^(2+2*(1.72:ℝ)) by
        rw [Real.rpow_add hp,Real.rpow_two,show (2:ℝ)*1.72=1.72*2 by ring,Real.rpow_mul hp.le,Real.rpow_two]; ring,
        show 4*p^(2+2*(1.72:ℝ))*((1/2:ℝ)^(-r-2)*p^(alpha*(-r-2))) =
          4*(1/2:ℝ)^(-r-2)*(p^(2+2*(1.72:ℝ))*p^(alpha*(-r-2))) by ring,
        ← Real.rpow_add hp]
      congr 2
      convert active_linear_exponent using 1; ring

theorem Block.block_Q_negative (b : Block) :
    (2:ℝ)^(2-r)*(b.P.curr:ℝ)^((1.72:ℝ)*(2-r)) ≤ (b.Q.curr:ℝ)^(2-r) ∧
      (b.Q.curr:ℝ)^(2-r) ≤ (1/2:ℝ)^(2-r)*(b.P.curr:ℝ)^((1.72:ℝ)*(2-r)) := by
  let p := (b.P.curr:ℝ)
  let q := (b.Q.curr:ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hq : 0 < q := Nat.cast_pos.mpr (b.Q_valid.1.trans_le b.Q_valid.2)
  have hneg : 2-r ≤ 0 := by norm_num [r]
  have h₁ := Real.rpow_le_rpow_of_nonpos hq b.Q_bounds.2 hneg
  have h₂ := Real.rpow_le_rpow_of_nonpos (show 0 < p^(1.72:ℝ)/2 by positivity) b.Q_bounds.1 hneg
  change (2*p^(1.72:ℝ))^(2-r) ≤ q^(2-r) at h₁
  change q^(2-r) ≤ (p^(1.72:ℝ)/2)^(2-r) at h₂
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),← Real.rpow_mul hp.le] at h₁
  rw [show p^(1.72:ℝ)/2=(1/2:ℝ)*p^(1.72:ℝ) by ring,
    Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) (by positivity),← Real.rpow_mul hp.le] at h₂
  exact ⟨h₁,h₂⟩

theorem history_rho {ω : ℝ} (hw : Irrational ω)
    (h₁ : CF.den hw 1=1)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩)
    (j N : ℕ) (hN : N+1=(blocks j).k) (hNQ : N+1 ≤ (blocks j).Q.curr) :
    let p := ((blocks j).P.curr:ℝ)
    (2:ℝ)^(2-r)*p^((1.72:ℝ)*(2-r)) ≤ (2*Real.pi)^2*rho ω r N ∧
    rho ω r N ≤ ((2:ℝ)^r*max (4*(1/2:ℝ)^(-r-2)) (4*(1/2:ℝ)^(2-r)))*
      p^((1.72:ℝ)*(2-r)) := by
  let b := blocks j
  let n := uIndex j+1
  let a : Assumptions ω 2 1 r 0 := ⟨hw,by norm_num,by norm_num,history_dioph hw h₁ hR hB,
    by norm_num [r],le_rfl,by norm_num [r]⟩
  obtain ⟨hp,hq⟩ := block_PQ hw hR hB j
  have hP : Fixed.P hw n = b.P.curr := by unfold Fixed.P; rw [hp]
  have hQ : Fixed.Q hw n = b.Q.curr := by unfold Fixed.Q; rw [hq]
  have hQk : (N:ℝ)+1 ≤ Fixed.Q hw n := by rw [hQ]; exact_mod_cast hNQ
  have hl := Fixed.star_floor hw a.bdd n
  have hlow := Fixed.block_future hw a hQk
  simp only [sub_zero] at hl hlow
  have hu := tail_arithmetic a (N := N) (history_future hw hR hB j)
  rw [hP,hQ] at hu
  rw [hQ] at hl
  have hNk : (N:ℝ)+1 = (b.k:ℝ) := by exact_mod_cast hN
  dsimp only
  refine ⟨(b.block_Q_negative.1.trans hl).trans hlow,hu.trans ?_⟩
  let V := (b.P.curr:ℝ)^((1.72:ℝ)*(2-r))
  have hG : gain r b.P.curr b.Q.curr ((N:ℝ)+1) ≤ (4*(1/2:ℝ)^(-r-2))*V := by
    rw [hNk]
    exact b.block_gain_pow b.k_bounds.1
  have hQ' : 4*(b.Q.curr:ℝ)^(2-r) ≤ (4*(1/2:ℝ)^(2-r))*V :=
    (mul_le_mul_of_nonneg_left b.block_Q_negative.2 (by norm_num : (0:ℝ)≤4)).trans_eq (by unfold V; ring)
  have hm := mul_le_mul_of_nonneg_left (max_le_max hG hQ') (by positivity : (0:ℝ)≤2^r)
  rw [← max_mul_of_nonneg _ _ (by unfold V; positivity : 0 ≤ V),← mul_assoc] at hm
  exact hm
end KAM.III.History
