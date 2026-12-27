import KAM.Supplement.BroadSlope
import KAM.Supplement.DelayedGeometry
import KAM.Supplement.LargeArith
import KAM.Supplement.WidePrevious

/-! Past and off-grid bounds used by the sparse derivative test for retained sequences. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

theorem slope_q_wideR {ω : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw) :
    ∀ᶠ j in atTop, 8*sp.P j < sp.Q j ∧ 8*cut (sp.P j) < sp.Q j := by
  have hPow := ((tendsto_rpow_atTop (by norm_num [alpha] : 0 < (1.72:ℝ)-alpha)).comp
    sp.p_top).eventually (eventually_ge_atTop (64:ℝ))
  filter_upwards [hPow,sp.crossover_bracket] with j hj hK
  let P : ℝ := sp.P j
  have hP₁ : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hP := zero_lt_one.trans_le hP₁
  have hk₁ : 1 ≤ kStar P := Real.one_le_rpow hP₁ (by norm_num [alpha])
  have hk : 64*kStar P ≤ P^(1.72:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hj (kStar_pos hP).le
    change kStar P*64 ≤ kStar P*P^(1.72-alpha) at h
    unfold kStar at h ⊢
    rw [← Real.rpow_add hP,show alpha+(1.72-alpha)=(1.72:ℝ) by ring] at h
    simpa only [mul_comm (P^alpha) 64] using h
  have hQ : P^(1.72:ℝ)/2 ≤ sp.Q j := (sp.Q_bounds j).1
  have hK' := (abs_le.mp (Profile.crossover_nearest hP)).2
  have h₁ : (8:ℝ)*(Profile.crossoverK P:ℝ) < sp.Q j := by linarith only [hk₁,hk,hQ,hK']
  have h₂ : 8*(sp.P j:ℝ) ≤ 8*(Profile.crossoverK P:ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK.1) (by norm_num)
  have h₃ : 8*(cut (sp.P j):ℝ) ≤ 8*(Profile.crossoverK P:ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)
  exact ⟨by exact_mod_cast h₂.trans_lt h₁,by exact_mod_cast h₃.trans_lt h₁⟩

def slopeBandWindow {ω : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw) (j : ℕ)
    (hP : 8*sp.P j < sp.Q j) : Window ω (sp.P j-1) := by
  have hp : 0 < sp.P j := ReadyPairs.den_pos hw _
  refine ⟨CF.pair hw (sp.index j+1),?_,?_,hw,sp.index j+1,rfl⟩
  · change sp.P j ≤ 8*(sp.P j-1+1)
    omega
  · change 8*(sp.P j-1+1) < sp.Q j
    rwa [Nat.sub_add_cancel hp]

theorem slope_off_divisorR {ω : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw) (j : ℕ)
    (hPQ : 8*sp.P j < sp.Q j) {i : ℤ} (hi : 8*|(i:ℝ)| ≤ sp.Q j)
    (ho : ¬((sp.P j:ℤ) ∣ i)) :
    (chord ω i)⁻¹ ≤ sp.P j := by
  let w := slopeBandWindow sp j hPQ
  have hp : w.P = sp.P j := rfl
  have hq : w.Q = sp.Q j := by rfl
  have hWide : 8*(w.P:ℝ) ≤ w.Q := by rw [hp,hq]; exact_mod_cast hPQ.le
  have hi' : 8*|(i:ℝ)| ≤ w.Q := hq.symm ▸ hi
  have ho' : i ∈ Lattice.off w.P := by rw [hp]; exact ho
  have b := Lattice.off_lower (w:=w) hWide hi' ho'
  rw [hp] at b
  exact (inv_le_iff_one_le_mul₀ (chord_pos hw (Lattice.off_ne ho'))).mpr b


theorem slope_windowR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) :
    ∀ᶠ j in atTop, SlopeWindow ω (h.P j) (h.Q j) (cut (h.P j)) := by
  have hgap := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).comp
    h.p_top).eventually_gt_atTop 2
  filter_upwards [slope_q_wideR h, hgap, eventually_gt_atTop 0] with j hj hg hj0
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
  simp only [Nat.succ_eq_add_one] at hj ⊢
  have hp : 1 ≤ (h.P (j+1):ℝ) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  refine ⟨hp,(h.Q_bounds _).1,(h.Q_bounds _).2,?_,?_,?_⟩
  · intro q hq hn
    have hm := hj.2
    exact High.before_den hw (k := h.index (j+1)+2) hq
      (show q < h.Q (j+1) by omega)
  · intro q hn hoff
    have ho : ¬ ((h.P (j+1):ℤ) ∣ (q:ℤ)) := by exact_mod_cast hoff
    apply slope_off_divisorR h (j+1) hj.1 _ ho
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have hm := hj.2
    exact_mod_cast (show 8*q ≤ h.Q (j+1) by omega)
  · intro q hq hl
    apply slope_past_point hp (Nat.cast_nonneg q)
    · have hd := Sharp.prefix_globalR h q hq
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
        show (4:ℕ) = 2*2 by decide,pow_mul,← mul_pow] at hd
      have hH := zero_lt_one.trans_le h.H_ge
      exact (le_of_sq_le_sq hd (by positivity)).trans
        (mul_le_mul_of_nonneg_right ((h.H_small _).trans
          (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))) (sq_nonneg _))
    · have hU := slope_old_cut hp (Nat.cast_nonneg (h.U (j+1))) hg
        (by exact_mod_cast (h.P_bounds (j+1)).2)
      have hu : q < h.U (j+1) := by exact_mod_cast hl.trans_lt hU
      have hQQ := (h.previous_Q j).trans (Real.rpow_le_rpow_of_exponent_le hp
        (by norm_num : (0.167775:ℝ) ≤ 0.168))
      exact (h.below_U j q hq hu).trans (add_le_add_left hQQ _)


end KAM.Supplement
