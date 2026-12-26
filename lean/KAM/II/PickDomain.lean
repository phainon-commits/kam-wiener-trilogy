import KAM.II.PickSize
import KAM.II.EnvelopeOutside

/-! The exceptional interval of carriers, and the small cases
where the zero observation already gives the required lower bound. -/
noncomputable section
namespace KAM.II.Window
open I I.Strip

def Eligible {ω : ℝ} {N : ℕ} (w : Window ω N) (A : ℝ) (q : ℕ) : Prop :=
  10*q ≤ N+1 ∧ w.P ≤ N+1 ∧ w.InRange A (4*(N+1))

variable {ω τ γ r s A t x : ℝ} {N q L : ℕ} {w : Window ω N}

theorem Eligible.range (he : w.Eligible (r-s) q) (h : Assumptions ω τ γ r s)
    (hl : N+1 ≤ L) (hu : L ≤ 4*(N+1)) : w.InRange (r-s) L := by
  have hh := he.2.2
  refine ⟨hl,he.2.1.trans hl,lt_of_le_of_lt (Nat.mul_le_mul_left 8 hu) hh.hi,?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (Nat.cast_nonneg L) (Nat.cast_le.mpr hu) (by linarith [h.weight])) (h.rho_pos N).le) hh.tail

theorem Eligible.decrease (_he : w.Eligible A q)
    (ha : 0 ≤ A) (hl : N+1 ≤ L) (hu : L ≤ 4*(N+1)) :
    gain A w.P w.Q ((N:ℝ)+1) ≤ 4^(A+2)*gain A w.P w.Q L := by
  have hk := first_pos N
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (show 0 < L by omega)
  have hq : (L:ℝ) ≤ 4*((N:ℝ)+1) := by exact_mod_cast hu
  rw [gain_scale hk hp]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hk).mpr hq) (by linarith))
    (gain_pos w.Ppos w.Qpos hp _).le

def fallback (γ A : ℝ) :=
  (1+10*(γ⁻¹)^2)*gainCost A +
    (1+(γ⁻¹)^2)*4^A*(1+8^A*(2*Real.pi)^2+gainCost A)

theorem fallback_pos (γ A : ℝ) : 0 < fallback γ A := by
  have := gainCost_pos A
  unfold fallback
  positivity

variable (w)

theorem small_amplitude (h : Assumptions ω τ γ r s)
    (hu : amplitude ω r t w.P q ((N:ℝ)+1) ≤ 1+10*(γ⁻¹)^2) :
    gain (r-s) w.P w.Q ((N:ℝ)+1)*amplitude ω r t w.P q ((N:ℝ)+1)
      ≤ fallback γ (r-s)*rho ω (r-s) N := by
  have hg := gainCost_pos (r-s)
  have hc := h.rho_pos N
  rw [mul_comm]
  apply (mul_le_mul hu (w.gain_rho h) (gain_pos w.Ppos w.Qpos (first_pos N) _).le
    (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hc.le

theorem bill_four (h : Assumptions ω τ γ r s) (hn : ¬w.InRange (r-s) (4*(N+1))) :
    (w.Q:ℝ)^2*((N:ℝ)+1)^(-(r-s)) ≤ 4^(r-s) *
      ((1+8^(r-s)*(2*Real.pi)^2+gainCost (r-s))*rho ω (r-s) N) := by
  have hu := w.bill_outside h (by omega) hn
  push_cast at hu
  have hk := first_pos N
  rw [Real.mul_rpow (by norm_num) hk.le,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  exact le_of_eq (by field_simp)

theorem ineligible (h : Assumptions ω τ γ r s) (hq : 0 < q)
    (ht : 0 < t) (ht1 : t ≤ 1) (hn : ¬w.Eligible (r-s) q) :
    gain (r-s) w.P w.Q ((N:ℝ)+1)*amplitude ω r t w.P q ((N:ℝ)+1)
      ≤ fallback γ (r-s)*rho ω (r-s) N := by
  have hk := first_pos N
  have hp := w.Ppos
  have hg := gainCost_pos (r-s)
  have hc := h.rho_pos N
  by_cases ha : 10*q ≤ N+1
  · by_cases hb : w.P ≤ N+1
    · have hu := w.bill_four h (fun he => hn ⟨ha,hb,he⟩)
      have hh : (w.P:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hb
      have he := amplitude_P h hq w.u.hq ht ht1 hk
      have hx : amplitude ω r t w.P q ((N:ℝ)+1) ≤
          (1+(γ⁻¹)^2)*(((N:ℝ)+1)/w.P)^2 := by
        have hz : 1 ≤ ((N:ℝ)+1)/w.P := (one_le_div hp).mpr hh
        have hy : ((N:ℝ)+1)/w.P ≤ (((N:ℝ)+1)/w.P)^2 := by nlinarith
        linarith only [he,hz,hy,mul_le_mul_of_nonneg_left hy (sq_nonneg (γ⁻¹))]
      apply (mul_le_mul_of_nonneg_left hx (gain_pos w.Ppos w.Qpos hk (r-s)).le).trans
      rw [gain_bill hk]
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ (1+10*(γ⁻¹)^2)*gainCost (r-s))) hc.le)
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu
        (by positivity : 0 ≤ 1+(γ⁻¹)^2)).trans_eq (by ring))
      exact le_of_eq (by field_simp)
    apply w.small_amplitude h
    have hx : (N:ℝ)+1 ≤ w.P := by exact_mod_cast Nat.le_of_not_ge hb
    have hy : ((N:ℝ)+1)/w.P ≤ 10 := ((div_le_one hp).mpr hx).trans (by norm_num)
    apply (amplitude_P h hq w.u.hq ht ht1 hk).trans
    linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg (γ⁻¹))]
  apply w.small_amplitude h
  have hx : ((N:ℝ)+1)/q ≤ 10 :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.le_of_not_ge ha)
  apply (amplitude_q h hq w.u.hq ht ht1 hk).trans
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (γ⁻¹))]

end KAM.II.Window
