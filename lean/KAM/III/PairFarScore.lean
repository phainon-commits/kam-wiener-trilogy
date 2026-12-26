import KAM.III.PairUScores
import KAM.III.CentralBase
import KAM.II.TransferLargest

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II

theorem lStar_rpow (p : ℝ) (hp : 0 < p) :
    lStar p = p^(alpha+0.0008) := by
  unfold lStar kStar
  rw [← Real.rpow_add hp]

theorem tail_exponent :
    2 + 1.72*r - 0.7525 + (alpha+0.0008)*(-r-1.5) ≤ 0 := by norm_num [r,alpha]

theorem far_score_bound {p q L : ℝ} (hp₁ : 1 ≤ p) (hq : 0 < q)
    (hqP : q ≤ 2*p^(1.72:ℝ)) (hL : lStar p ≤ L) :
    gain r p q L * (Real.sqrt (L*(4*p^(0.495:ℝ)))/p) ≤
      (2*(2:ℝ)^r)*q^(2-r) := by
  have hp := zero_lt_one.trans_le hp₁
  have hl := (lStar_pos hp).trans_le hL
  have hqbound : q^r ≤ (2:ℝ)^r*p^(1.72*r) := by
    have hh := Real.rpow_le_rpow hq.le hqP (by norm_num [r] : 0≤r)
    change q^r ≤ (2*p^(1.72:ℝ))^r at hh
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← Real.rpow_mul hp.le] at hh
    exact hh
  have hdec : L^(-r-1.5) ≤ (lStar p)^(-r-1.5) :=
    Real.rpow_le_rpow_of_nonpos (lStar_pos hp) hL (by norm_num [r])
  have hshape : gain r p q L * (Real.sqrt (L*(4*p^(0.495:ℝ)))/p) =
      (2*q^(2-r))*q^r * (p^(2-0.7525:ℝ)*L^(-r-1.5)) := by
    have he : Real.sqrt (4:ℝ) = 2 := by
      rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [gain,Real.sqrt_mul hl.le,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),he,
      Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
      show (0.495:ℝ)*(1/2)=0.2475 by norm_num,mul_pow]
    have hLp : L^(-r-2)*L^(1/2:ℝ) = L^(-r-1.5) := by
      rw [← Real.rpow_add hl]
      congr 1
      ring
    have hQp : q^(2-r)*q^r = q^2 := by
      rw [← Real.rpow_add hq,show (2-r)+r=2 by ring,Real.rpow_two]
    have hPp : p^2*p^(0.2475:ℝ)/p = p^(2-0.7525:ℝ) := by
      calc
        _ = (p^(2:ℝ)*p^(0.2475:ℝ))/p^(1:ℝ) := by rw [Real.rpow_two,Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hp,← Real.rpow_sub hp]
          congr 1
          norm_num
    rw [← hLp,show 2*q^(2-r)*q^r=2*(q^(2-r)*q^r) by ring,hQp,← hPp]
    ring
  change gain r p q L * (Real.sqrt (L*(4*p^(0.495:ℝ)))/p) ≤ (2*(2:ℝ)^r)*q^(2-r)
  rw [hshape]
  calc
    _ ≤ (2*q^(2-r))*((2:ℝ)^r*p^(1.72*r)) *
        (p^(2-0.7525:ℝ)*(lStar p)^(-r-1.5)) := by gcongr
    _ = (2*(2:ℝ)^r)*q^(2-r)*p^(2 + 1.72*r - 0.7525 + (alpha+0.0008)*(-r-1.5)) := by
      rw [lStar_rpow p hp,← Real.rpow_mul hp.le]
      rw [show 2 + 1.72*r - 0.7525 + (alpha+0.0008)*(-r-1.5) =
        (1.72*r)+(2-0.7525)+(alpha+0.0008)*(-r-1.5) by ring,Real.rpow_add hp,Real.rpow_add hp]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hp₁ tail_exponent)

variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

theorem far_score (j : ℕ) {L : ℝ} (hL : lStar (h.P j) ≤ L) :
    gain r (h.P j) (h.Q j) L *
      (Real.sqrt (L*(4*(h.P j:ℝ)^(0.495:ℝ)))/(h.P j:ℝ)) ≤
      (2*(2:ℝ)^r)*(h.Q j:ℝ)^(2-r) :=
  far_score_bound (Nat.one_le_cast.mpr (den_pos hw _))
    (Nat.cast_pos.mpr (den_pos hw _)) (h.Q_bounds j).2 hL
theorem central_score (j : ℕ) {k L C : ℝ} (hk : 0 < k) (hL : k ≤ L) (hC : 0 ≤ C) :
    gain r (h.P j) (h.Q j) L * (1+C*(1+L/kStar (h.P j))*(h.P j:ℝ)^(-c₀)) ≤
      (1+C*(2+(2:ℝ)^r))*h.secondProfile j k := by
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  let x := kStar p
  let Z := h.secondProfile j k
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr (den_pos hw _)
  have hp := zero_lt_one.trans_le hp₁
  have hx := kStar_pos hp
  have hl := hk.trans_le hL
  have hpow : p^(-c₀) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp₁ (by norm_num [c₀])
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
  change gain r p q L*(1+C*(1+L/x)*p^(-c₀)) ≤ _
  calc
    _ ≤ gain r p q L*(1+C*(1+L/x)) := by
      apply mul_le_mul_of_nonneg_left _ hgn
      apply add_le_add_right _ _
      exact mul_le_of_le_one_right (by positivity) hpow
    _ = gain r p q L + C*(gain r p q L+gain r p q L*(L/x)) := by ring
    _ ≤ Z+C*(Z+(1+(2:ℝ)^r)*Z) :=
      add_le_add hg (mul_le_mul_of_nonneg_left (add_le_add hg hLin) hC)
    _ = _ := by ring

end KAM.III.SparsePairs

