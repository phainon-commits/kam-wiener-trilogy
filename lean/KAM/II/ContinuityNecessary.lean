import KAM.II.ContinuityRows
import KAM.I.ShellPhysical
import KAM.II.Base

/-! A common obstruction to uniform continuity and compactness from the (1,q-1) pair. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Filter Topology
open Wiener (X)
variable {ω τ γ C r s T A B : ℝ}

theorem StableRows.coeff (hu : StableRows (actual ω r s) T)
    (hw : Irrational ω) (hs : 0 ≤ s) (hp : 0 < A) (ht : 1/A ≤ T)
    (hB : 0 < B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (a b : X) (h : Box ω τ γ C r n 1 A a b), ‖b‖ ≤ 1 →
      Fit.Bidisk (h.difference s) (Metric.ball 0 2) B →
      ‖Fit.pairCoeff (h.difference s) 1 0 n‖ < ε := by
  let y := min (1/2:ℝ) (ε/4/(2*B))
  let x := min (1/2:ℝ) ((y*(ε/4))/(2*B))
  have hy : 0 < y := by unfold y;positivity
  have hx : 0 < x := by unfold x;positivity
  have hy' : y ≤ 1/2 := min_le_left _ _
  have hx' : x ≤ 1/2 := min_le_left _ _
  have hu' : y*(2*B) ≤ ε/4 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hv' : x*(2*B) ≤ y*(ε/4) := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [hu.samples (τ:=τ) (γ:=γ) (C:=C) hw hs hp ht hx hx' hy hy'
    (show 0 < x*(y*(ε/4)) by positivity)] with n hn
  intro a b h hb hd
  refine (mixed_bound hd hx hx' hy hy' n).trans_lt ?_
  have h₁ := (inv_mul_le_iff₀ hx).mpr (hn a b h hb)
  have h₂ := (inv_mul_le_iff₀ hy).mpr (show x*(2*B) +
      x⁻¹ * ‖(h.difference s y x - h.difference s y 0) n‖ ≤ y*(ε/2) by linarith)
  linarith

theorem StableRows.kernel (hu : StableRows (actual ω r s) T)
    (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r) (hT : 0 < T) :
    Tendsto (Strip.K ω (r-s)) atTop (𝓝 0) := by
  obtain ⟨u,hu₀,hl⟩ := low_exists a.reg
  obtain ⟨B,hB,hd⟩ := Box.bidisk (γ := γ) a.out a.irr a.bdd
    (h.packet_available a.irr a.out a.bdd)
  have h0 := small_pos τ h.positive r
  let A := 8 / min T (min 1 (small τ C r))
  have hp : 0 < A := by unfold A; positivity
  have he : 8 / A = min T (min 1 (small τ C r)) := by unfold A; field_simp
  have h1 : 4 / A ≤ small τ C r :=
    (div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) hp.le).trans
      (he.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h2 := he.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht : 1/A ≤ T := (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 8) hp.le).trans
    (he.le.trans (min_le_left _ _))
  have hφ := Strip.phi_pos a.irr a.bdd 1
  have hp' := Jet.gridConstant_pos a.irr hp 1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop 3,hu.coeff (τ:=τ) (γ:=γ) (C:=C)
    a.irr a.out hp ht (mul_pos hB hφ) (mul_pos hp' hε)] with q hq hh
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have hq' : (2:ℝ) ≤ (↑(p+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ p+1 by omega)
  obtain ⟨b,hb,hb'⟩ := Jet.cosine (p := p) (q := p+1) a.reg (by omega) (by omega)
  have hbox : Box ω τ γ C r (p+1:ℕ) 1 A u b :=
    ⟨h,hq',le_rfl,by linarith,hp,h1,h2,hu₀,low_cut hl,high_band hb hb' (by omega) (by omega)⟩
  have hm := mixed_row hbox hl hb' (by omega) a.irr a.out (hd hbox)
  rw [Real.dist_eq,sub_zero,abs_of_pos (Strip.K_pos a.irr (r-s) (Nat.succ_pos p))]
  exact lt_of_mul_lt_mul_left (hm.trans_lt (hh u b hbox hb (hd hbox))) hp'.le

end KAM.II
