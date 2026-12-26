import KAM.I.ShellSeed

/-! Restarting the Newton process with an entire band and a common budget. -/
noncomputable section
namespace KAM.I.Shell
open Newton Strip

structure Regime (ω τ γ C r : ℝ) : Prop where
  tau : 0 ≤ τ
  gamma : 0 < γ
  dio : dioph ω τ γ
  positive : 0 < C
  bounds : ∀ σ : ℝ, 0 < σ → SingleCost ω σ (scale τ C σ)
  smooth : 2*τ+1 ≤ r

structure Prefix (ω τ C r L x m : ℝ) (f u : Strip.Seq) : Prop where
  force : Force f
  solution : Solution ω (radius L) f u
  slope : size (radius L) (D u) ≤ K τ C r * x * m

structure Restart (ω τ C r L x a : ℝ) (F u v : Strip.Seq) : Prop where
  produced : Produced ω τ C (radius L) (delta L) (err r L x a) F u v
  size_le : size (radius L) (v-u) ≤ delta L * outlay τ C r L x a
  slope_le : size (radius L) (D v - D u) ≤ outlay τ C r L x a
  refined : ∀ V : ℕ → ℝ, (∀ i, Costs ω (width (radius L) (delta L) i)
    (loss (delta L) i) (V i)) → ∀ q B : ℝ, 0 ≤ q → 0 ≤ B → (∀ i, (V i)^2 ≤ B * q^i) →
    size (radius L) (v-u) ≤ 120 * B * (err r L x a * ∑' i, Flux.envelope q i)

variable {L C τ r x a m ω γ : ℝ} {f g F u : Strip.Seq}

theorem Regime.setup (h : Regime ω τ γ C r) (hL : 1 ≤ L) (hx : 0 ≤ x)
    (hs : x ≤ small τ C r) (ha : 0 ≤ a) (ha' : a ≤ 1) (hF : Force F) :
    Setup ω τ γ C (radius L) (delta L) (err r L x a) F := by
  have hl : 0 < L := by linarith
  have hb := band_pos r
  have hk := K_pos τ h.positive r
  have ht := ratio_lower h.tau
  refine ⟨h.tau,h.gamma,h.dio,h.positive,h.bounds,hF,(radius_pos hl).le,
    delta_pos hl,width_le hL,by unfold err; positivity,?_⟩
  rw [mul_right_comm,bill τ C r x a hl]
  have hd := (outlay_le hL h.positive h.smooth hx ha).trans
    (mul_le_of_le_one_right (mul_nonneg hk.le hx) ha')
  exact (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ ratio τ)).trans
    ((small_product h.tau h.positive hs).1.trans (by norm_num))

theorem Regime.restart (h : Regime ω τ γ C r) (hL : 1 ≤ L) (hx : 0 ≤ x)
    (hs : x ≤ small τ C r) (ha : 0 ≤ a) (hm : 0 ≤ m) (hb : m+a ≤ 1)
    (hF : Force F) (hu : Prefix ω τ C r (L/2) x m f u)
    (ht : Approx ω (2*radius L) (err r L x a) F u) :
    ∃ v, Prefix ω τ C r L x (m+a) F v ∧ Restart ω τ C r L x a F u v := by
  have hl : 0 < L := by linarith
  have setup := h.setup hL hx hs ha (by linarith) hF
  have hw : radius (L/2) = 2*radius L := by unfold radius; ring
  have h₁ := hu.slope
  rw [hw] at h₁
  have h₂ := outlay_le hL h.positive h.smooth hx ha
  have h₃ := mul_le_of_le_one_right (mul_nonneg (K_pos τ h.positive r).le hx) hb
  have h₄ := (small_product h.tau h.positive hs).2
  have hstate : State ω τ C (radius L) (delta L) (err r L x a) F 0 u := by
    constructor
    · rwa [width_init]
    · rw [width_init,budget,loss_zero,
        show errors τ C (delta L) (err r L x a) 0 = err r L x a from rfl,bill τ C r x a hl]
      linarith
  obtain ⟨v,hv,hp,hw',hd,hr⟩ := setup.solve hstate
  rw [bill τ C r x a hl] at hw' hd
  refine ⟨v,⟨hF,hv,?_⟩,⟨hp,hw',hd,hr⟩⟩
  have hj := ht.deriv.restrict (show radius L ≤ 2*radius L by linarith [radius_pos hl])
  have hsum := ((hv.deriv.sub hj.1).1.add hj.1).2
  rw [sub_add_cancel] at hsum
  linarith [hj.2]

theorem force_add_scaled (hf : Force f) (hg : Force g) (c : ℂ) : Force (f + c • g) :=
  ⟨fun ρ => ((hf.1 ρ).add ((hg.1 ρ).scale c).1).1, by simp [hf.2,hg.2]⟩

theorem Regime.add_band {c : ℂ} (h : Regime ω τ γ C r) (hL : 1 ≤ L)
    (hx : 0 ≤ x) (hs : x ≤ small τ C r) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hb : m+a ≤ 1) (hc : ‖c‖ ≤ 2*x)
    (hu : Prefix ω τ C r (L/2) x m f u) (hg : Band r L a g)
    (hw : Wiener.Mem (Wiener.weight r) g) (ht : RealSeq u ∨ x ≤ small τ C r / L) :
    ∃ v, Prefix ω τ C r L x (m+a) (f + c • g) v ∧
      Restart ω τ C r L x a (f + c • g) u v := by
  have hl : 0 < L := by linarith
  apply h.restart hL hx hs ha hm hb (force_add_scaled hu.force hg.1 c) hu
  have h₁ := hu.solution
  have h₂ := hu.slope
  rw [show radius (L/2) = 2*radius L by unfold radius; ring] at h₁ h₂
  apply seed hl (by linarith [h.smooth,h.tau]) hx hc hu.force hg hw h₁
  refine ht.imp_right ?_
  intro hd
  have hk := K_pos τ h.positive r
  have hj := (norm_by_derivative h₁.deriv h₁.normalized).trans h₂
  have h₃ := mul_le_of_le_one_right (mul_nonneg hk.le hx) (show m ≤ 1 by linarith)
  refine hj.trans (h₃.trans ?_)
  rw [le_div_iff₀ hl, mul_assoc]
  rw [le_div_iff₀ hl] at hd
  exact (small_product h.tau h.positive hd).2.trans (by norm_num)

end KAM.I.Shell
