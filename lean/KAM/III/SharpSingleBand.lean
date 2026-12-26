import KAM.III.SharpSingle

/-! The extremely high carriers pay at most one sharp linear response plus the spacing error. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {δ : ℝ}

theorem single_band (h : SparsePairs hw) (j : ℕ) (hl : 0 < L)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : (h.Q j:ℝ) ≤ δ*L)
    (hk : N+1 ≤ h.Q j) (hA : 0 ≤ A)
    (hb : ∀ q : ℕ, N < q → 4*Real.pi^2*Strip.K ω r q ≤ A) (hF : ∀ i, ‖F i‖ ≤ 1) :
    Retain ω L F δ (A*(1+64*δ)+farCost*(h.Q j:ℝ)^(2-r)*δ) := by
  intro s ht
  have := farCost_pos
  rcases s.eq_empty_or_nonempty with rfl|hs'
  · rw [Finset.sum_empty]; positivity
  obtain ⟨a,ha,hc⟩ := s.exists_min_image (chord ω) hs'
  have hi := ht a ha
  have hq : (h.Q j:ℝ) ≤ (a:ℝ) := hs.trans ((mul_le_mul_of_nonneg_right
    (by linarith : δ ≤ 1-δ) (Nat.cast_nonneg L)).trans hi.bounds.1)
  have hqa : h.Q j ≤ a.natAbs := by
    have hx : (h.Q j:ℤ) ≤ a := by exact_mod_cast hq
    omega
  rw [← Finset.add_sum_erase _ _ ha]
  exact add_le_add (sharp_one hl hd he hi (hF a) (hb _ (hk.trans hqa)))
    (far_sum h j hl hd he hs s ht ha hc hF)

theorem high_extreme {m : ℝ} (hp : 0 < P) (hm : 0 ≤ m)
    (hl : (Q:ℝ)*(P:ℝ)^(0.01:ℝ) ≤ L) :
    (Q:ℝ) ≤ widthCost P m*L := by
  have hh := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp : 1 ≤ (P:ℝ))
    (by norm_num : (-0.01:ℝ) ≤ -0.0005)
  have ht := hh.trans (width_ge hm)
  rw [Real.rpow_neg (by positivity)] at ht
  refine le_trans ?_ (mul_le_mul ht hl (by positivity) (width_pos hp hm).le)
  rw [mul_left_comm,inv_mul_cancel₀ (by positivity),mul_one]

end KAM.III.Sharp
