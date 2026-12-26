import KAM.III.PairEnvelopeLinear

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

def firstProfile (j : ℕ) (k t : ℝ) : ℝ :=
  max ((CF.pair hw (h.index j+1)).W r)
    (gain r (h.U j) (h.P j) k * max 1 (Real.sqrt (t*k*(h.U j:ℝ)^(4-r))))

def secondProfile (j : ℕ) (k : ℝ) : ℝ :=
  max ((h.Q j:ℝ)^(2-r)) (gain r (h.P j) (h.Q j) k)

def thirdProfile (j : ℕ) (k : ℝ) : ℝ :=
  max (k^(2-r)) ((h.U (j+1):ℝ)^(4-r))

theorem W_U (j : ℕ) :
    (h.U j:ℝ)^(4-r) ≤ (CF.pair hw (h.index j)).W r :=
  by
    let u : ℝ := h.U j
    let p : ℝ := h.P j
    have hu : 0 < u := Nat.cast_pos.mpr (den_pos hw _)
    have hp : u^2 ≤ p := by dsimp [u,p]; exact_mod_cast (h.P_bounds j).1
    change u^(4-r) ≤ u^(-r)*p^2
    rw [sub_eq_add_neg, Real.rpow_add hu, mul_comm (u^(4:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.le _)
    rw [show (4:ℝ)=2*2 by norm_num,Real.rpow_mul hu.le,Real.rpow_two,Real.rpow_two]
    gcongr

theorem first_range (j : ℕ) {k t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (hk : (h.U j:ℝ) ≤ k) (hP : k ≤ h.P j) :
    h.firstProfile j k t ≤ envelope hw k t ∧ envelope hw k t ≤ 4*h.firstProfile j k t := by
  have hkp : 0 < k := (Nat.cast_pos.mpr (den_pos hw (h.index j))).trans_le hk
  rw [h.envelope_block hkp ht' (n := h.index j) hk hP]
  let g := gain r (h.U j) (h.P j) k
  let X := t*k*(h.U j:ℝ)^(4-r)
  let Y := t*k*(CF.pair hw (h.index j)).W r
  have hg : 0 ≤ g := by unfold g gain; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hXY : X ≤ Y := mul_le_mul_of_nonneg_left (h.W_U j) (mul_nonneg ht hkp.le)
  have hYX : Y ≤ 4*X := (mul_le_mul_of_nonneg_left (h.denW_global (h.index j))
    (mul_nonneg ht hkp.le)).trans_eq (by unfold X U; ring)
  have hA : g*max 1 (Real.sqrt X) ≤ g*max 1 (Real.sqrt Y) :=
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (Real.sqrt_le_sqrt hXY)) hg
  have hB : max 1 (Real.sqrt Y) ≤ 4*max 1 (Real.sqrt X) := by
    apply max_le
    · have he : (1:ℝ) ≤ max 1 (Real.sqrt X) := le_max_left _ _
      linarith
    have he := Real.sqrt_le_sqrt hYX
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at he
    have hf : Real.sqrt X ≤ max 1 (Real.sqrt X) := le_max_right _ _
    linarith [Real.sqrt_nonneg X]
  change max _ (g*max 1 (Real.sqrt X)) ≤ max (g*max 1 (Real.sqrt Y)) _ ∧
    max (g*max 1 (Real.sqrt Y)) _ ≤ 4*max _ (g*max 1 (Real.sqrt X))
  constructor
  · exact max_le (le_max_of_le_right (h.star_U j).1) (le_max_of_le_left hA)
  · exact max_le ((mul_le_mul_of_nonneg_left hB hg).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))))
      ((h.star_U j).2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))

end KAM.III.SparsePairs

