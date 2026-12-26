import KAM.III.SharpNearBill

/-! Retain the central saving when the prefactor can be large. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open SparsePairs

theorem score_with_error (h : SparsePairs hw) (j : ℕ) {k L C : ℝ} (hk : 0 < k) (hL : k ≤ L) (hC : 0 ≤ C) :
    gain r (h.P j) (h.Q j) L * (1+C*(1+L/kStar (h.P j))*(h.P j:ℝ)^(-c₀)) ≤
      h.secondProfile j k*(1+(C*(2+(2:ℝ)^r))*(h.P j:ℝ)^(-c₀)) := by
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  let x := kStar p
  let Z := h.secondProfile j k
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hp₁
  have hx := kStar_pos hp
  have hl := hk.trans_le hL
  have hg : gain r p q L ≤ Z :=
    (gain_mono hk hL (by norm_num [r]) p q).trans (le_max_right _ _)
  have hgn : 0 ≤ gain r p q L := by unfold gain; positivity
  have hZ : 0 ≤ Z := hgn.trans hg
  have hLin : gain r p q L*(L/x) ≤ (1+(2:ℝ)^r)*Z := by
    by_cases hLx : L ≤ x
    · exact (mul_le_of_le_one_right hgn ((div_le_one₀ hx).2 hLx)).trans
        (hg.trans (le_mul_of_one_le_left hZ (le_add_of_nonneg_right (by positivity))))
    have hneg : -r-1 ≤ 0 := by norm_num [r]
    have hD := Real.rpow_le_rpow_of_nonpos hx (le_of_not_ge hLx) hneg
    have hM (v : ℝ) (hv : 0 < v) : gain r p q v*(v/x) =
        ((p*q)^2/x)*v^(-r-1) := by
      unfold gain
      have hh : v^(-r-2)*v = v^(-r-1) := by
        calc
          _ = v^(-r-2)*v^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hv]; congr 1; ring
      rw [← hh]
      ring
    rw [hM L hl]
    refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
    rw [← hM x hx,div_self hx.ne',mul_one]
    exact (h.crossing_gain j).trans
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity : (0:ℝ)≤2^r)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1)) hZ))
  have he := add_le_add hg hLin
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ C*p^(-c₀) by positivity)
  change gain r p q L*(1+C*(1+L/x)*p^(-c₀)) ≤ Z*(1+(C*(2+2^r))*p^(-c₀))
  linarith only [hg,hh]

end KAM.III.Sharp
