import KAM.I.JacobiWaveCoupling

/-! Precise high- and low-shell hypotheses for polynomial fitting. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology
open Wiener (X L1)

variable {ω τ γ C r s t c B : ℝ} {x : X} {n : ℕ}

def radii (τ C r c t : ℝ) : Prop :=
  0 < c ∧ 8*c ≤ small τ C r ∧ 2*c ≤ 1 ∧ 0 < t ∧ t ≤ small τ C r ∧ t ≤ 1

theorem radii.disk (h : radii τ C r c t) {z : ℂ} (hz : ‖z‖ = 2*c/level n) :
    Allowed τ C r n z := by
  apply Or.inr
  rw [hz]
  exact div_le_div_of_nonneg_right (by linarith [h.1,h.2.1]) (level_pos n).le

theorem radii.real (h : radii τ C r c t) (n : ℕ) : Allowed τ C r n (t:ℂ) :=
  .inl ⟨Complex.conj_ofReal _,by simpa [abs_of_pos h.2.2.2.1] using h.2.2.2.2.1⟩

theorem Regime.disk_phi (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hr : s ≤ r) (hk : BddAbove (Set.range (Strip.K ω (r-s))))
    (hwave : packet ω τ C r s) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c t : ℝ}, radii τ C r c t →
      Fit.DiskData ω r s c t
        (fun x i => B * Fit.mass x i * phi ω (r-s) (Fit.size i))
        (fun x i => B * Fit.mass x i * phi ω (r-s) (min (Fit.size i : ℝ) (1/t)))
        (actual ω r s) := by
  obtain ⟨B,hB,hphi⟩ := h.phi_estimate hw hk hwave
  refine ⟨B,hB,?_⟩
  intro c t H
  have ht := H.2.2.2.1
  apply h.to_disk hw hs hr hk H.1 H.2.1 ht H.2.2.2.2.1
  · intro x hx n _
    have h₁ : 1 ≤ min (level n) (1/t) :=
      le_min (level_ge n) ((le_div_iff₀ ht).mpr (by simpa using H.2.2.2.2.2))
    have he : ‖(t:ℂ)‖ * min (level n) (1/t) ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
      exact (le_div_iff₀' ht).mp (min_le_right _ _)
    have h₂ := hphi (Jet.unpack r x) (from_unit r x hx) n _ (H.real n) _ h₁ (min_le_left _ _) he
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,charge_eq] at h₂
    rw [level_cast]
    exact h₂.trans_eq (by ring)
  · intro x hx n z hz
    have he : ‖z‖ * level n ≤ 1 := by
      rw [hz,div_mul_cancel₀ _ (level_pos n).ne']
      exact H.2.2.1
    have h₂ := hphi (Jet.unpack r x) (from_unit r x hx) n z (H.disk hz) _
      (level_ge n) le_rfl he
    rw [charge_eq] at h₂
    rw [level_cast]
    exact h₂.trans_eq (by ring)

theorem Regime.disk_power (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) {m : ℕ}
    (hb : BddAbove (Set.range (Envelope.H m (Strip.K ω (r-s))))) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c t : ℝ}, radii τ C r c t →
      Fit.DiskData ω r s c t
        (fun x i => B * Fit.mass x i / (Fit.size i : ℝ)^m)
        (fun x i => B * Fit.mass x i / (Fit.size i : ℝ)^m)
        (actual ω r s) := by
  have hk := (K_weight ω (r-s)).bdd hb
  rw [H_eq_K] at hb
  have ha : 0 ≤ r-s-m := by linarith [K_exponent hw hb]
  obtain ⟨V,hV⟩ := hb
  have hv : 0 < V := (Strip.K_pos hw (r-s-m) (q := 1) zero_lt_one).trans_le
    (hV (Set.mem_range_self _))
  have hm : TwoMajorant ω (r-s-m) 0 V 1 := by
    intro k hpos
    have hj := hV (Set.mem_range_self k)
    rw [Strip.K_ratio] at hj
    have hh : 0 < (k:ℝ) := by exact_mod_cast hpos
    refine ((div_le_iff₀ (Real.rpow_pos_of_pos hh _)).mp hj).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hv.le
  let B := max 1 (refined (r-s-m) r s * V * 2)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have bound (x : X) (hx : ‖x‖ ≤ 1) (n : ℕ) (z : ℂ) (hz : Allowed τ C r n z) :
      Wiener.size (Wiener.weight s)
        (incrementAt ω τ C r n (Jet.unpack r x) z 1) ≤
        ‖z‖ * (B * Fit.mass x n / (Fit.size n : ℝ)^m) := by
    have d : Data r (Jet.unpack r x) := from_unit r x hx
    have hh := h.change_refined d hz (θ := 1) (by simp) hs hw hm le_rfl ha hv zero_lt_one
    dsimp only at hh
    rw [charge_eq,show s+(r-s-m)-r = -(m:ℝ) by ring,Real.rpow_neg (level_pos n).le,
      Real.rpow_natCast,neg_zero,Real.rpow_zero] at hh
    rw [level_cast]
    refine hh.trans ?_
    have h₁ : 0 ≤ Fit.mass x n := norm_nonneg _
    have h₂ := level_pos n
    have h₃ := mul_le_mul_of_nonneg_right (show refined (r-s-m) r s * V * 2 ≤ B
      from le_max_right _ _) (show 0 ≤ ‖z‖ * Fit.mass x n / (level n)^m by positivity)
    simp only [div_eq_mul_inv] at h₃ ⊢
    linarith
  refine ⟨B,hB,?_⟩
  intro c t H
  apply h.to_disk hw hs (by linarith [Nat.cast_nonneg (α := ℝ) m]) hk H.1 H.2.1
    H.2.2.2.1 H.2.2.2.2.1
  · intro x hx n _
    simpa [abs_of_pos H.2.2.2.1] using bound x hx n t (H.real n)
  · exact fun x hx n z hz => bound x hx n z (H.disk hz)

end KAM.I.Shell
