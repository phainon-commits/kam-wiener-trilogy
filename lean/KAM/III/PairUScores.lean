import KAM.III.PairWindow

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

theorem U_base_exact {N j : ℕ} (w : Window ω N) (he : w.u = CF.pair hw (h.index j)) :
    w.baseWeight r = (w.P:ℝ)^2*w.u.W r := by
  have hp : (w.P:ℝ) = h.U j := by unfold Window.P; rw [he]; rfl
  have hq : (w.Q:ℝ) = h.P j := by unfold Window.Q; rw [he]; rfl
  have hB : (w.P:ℝ)^2*w.u.W r = w.jumpWeight r := by
    unfold CF.Pair.W Window.jumpWeight
    rw [← mul_assoc,← Real.rpow_two,← Real.rpow_add w.Ppos]
    rfl
  rw [hB,Window.baseWeight,max_eq_right]
  have hW := h.W_U j
  rw [← hB,hp,he]
  have hpow : 1 ≤ (h.U j:ℝ)^(0.99:ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (den_pos hw _)) (by norm_num)
  refine hpow.trans ?_
  have hg := mul_le_mul_of_nonneg_left hW (sq_nonneg (h.U j:ℝ))
  have hU : 0 < (h.U j:ℝ) := Nat.cast_pos.mpr (den_pos hw _)
  rw [← Real.rpow_two,← Real.rpow_add hU,show (2:ℝ)+(4-r)=0.99 by norm_num [r],Real.rpow_two] at hg
  exact hg

theorem U_score {N j : ℕ} (w : Window ω N) (he : w.u = CF.pair hw (h.index j))
    {t : ℝ} (_ht : 0 ≤ t) :
    w.envelope r t (w.baseWeight r) =
      max (rho ω r N) (gain r w.P w.Q ((N:ℝ)+1) *
        Real.sqrt (t*((N:ℝ)+1)*(CF.pair hw (h.index j)).W r)) := by
  unfold Window.envelope
  rw [h.U_base_exact w he,show t*((N:ℝ)+1)*((w.P:ℝ)^2*w.u.W r)=
    (w.P:ℝ)^2*(t*((N:ℝ)+1)*w.u.W r) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq w.Ppos.le,mul_comm (w.P:ℝ),mul_div_assoc,mul_div_cancel_right₀ _ w.Ppos.ne',
    he]

include h in
theorem envelope_rho_lower (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    rho ω r N ≤ 2^r*envelope hw ((N:ℝ)+1) t := by
  obtain ⟨n,hn,hn'⟩ := CF.bracket hw (show 1 ≤ N+1 by omega)
  have hp : Fixed.P hw n ≤ (N:ℝ)+1 := by
    simpa [Fixed.P] using (Nat.cast_le.mpr hn : (CF.den hw n:ℝ) ≤ ((N+1:ℕ):ℝ))
  have hq : (N:ℝ)+1 ≤ Fixed.Q hw n := by
    simpa [Fixed.Q] using (Nat.cast_le.mpr hn'.le : ((N+1:ℕ):ℝ) ≤ (CF.den hw (n+1):ℝ))
  exact (h.rho_envelope N).1.trans (mul_le_mul_of_nonneg_left
    (h.envelope_mono_time (first_pos N) ht hp hq ht') (by positivity))

theorem U_envelopes {N j : ℕ} (w : Window ω N) (he : w.u = CF.pair hw (h.index j))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hk : (h.U j:ℝ) ≤ (N:ℝ)+1) :
    envelope hw ((N:ℝ)+1) t ≤ max 1 (CF.tailCost r)*w.envelope r t (w.baseWeight r) ∧
      w.envelope r t (w.baseWeight r) ≤ max 1 (2^r)*envelope hw ((N:ℝ)+1) t := by
  have hk' : (N:ℝ)+1 ≤ h.P j := by
    have hh := w.Q_ge
    unfold Window.Q at hh
    rw [he] at hh
    exact hh
  have hE := h.envelope_block (first_pos N) ht' (n := h.index j) hk hk'
  have hE₀ := h.envelope_block (first_pos N) (t := 0) (by norm_num) (n := h.index j) hk hk'
  have hrho := h.envelope_rho_lower N ht ht'
  have hcomp := (h.rho_envelope N).2
  rw [hE₀] at hcomp
  unfold active at hcomp
  simp only [zero_mul,Real.sqrt_zero,max_eq_left (show (0:ℝ) ≤ 1 by norm_num),mul_one] at hcomp
  have hstar := (le_max_right _ _).trans hcomp
  have hkGain := (le_max_left _ _).trans hcomp
  rw [h.U_score w he ht,hE]
  unfold active Window.P Window.Q
  rw [he]
  let g := gain r (CF.pair hw (h.index j)).q (CF.pair hw (h.index j)).Q ((N:ℝ)+1)
  let S := Real.sqrt (t*((N:ℝ)+1)*(CF.pair hw (h.index j)).W r)
  have hg : 0 ≤ g := by unfold g gain; positivity
  change max (g*max 1 S) _ ≤ max 1 (CF.tailCost r)*max (rho ω r N) (g*S) ∧
    max (rho ω r N) (g*S) ≤ max 1 (2^r)*max (g*max 1 S) _
  have hρ : 0 ≤ rho ω r N := (by simpa using (h.data.rho_pos N).le)
  have heP : 0 ≤ max (rho ω r N) (g*S) := hρ.trans (le_max_left _ _)
  have hE₂ : 0 ≤ max (g*max 1 S) (Fixed.star hw r (h.index j)) := by positivity
  refine ⟨max_le ?_ (hstar.trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) hρ ((CF.tailCost_pos r).le.trans (le_max_right _ _)))),?_⟩
  · rw [mul_max_of_nonneg _ _ hg,mul_one]
    exact max_le (hkGain.trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) hρ ((CF.tailCost_pos r).le.trans (le_max_right _ _))))
      ((le_max_right _ _).trans (le_mul_of_one_le_left heP (le_max_left _ _)))
  · rw [hE] at hrho
    exact max_le (hrho.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE₂))
      (((mul_le_mul_of_nonneg_left (le_max_right _ _) hg).trans (le_max_left _ _)).trans
        (le_mul_of_one_le_left hE₂ (le_max_left _ _)))

end KAM.III.SparsePairs
