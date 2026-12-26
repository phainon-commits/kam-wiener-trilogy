import KAM.I.NewtonHolCompose
import KAM.I.StripFixed

/-! The holomorphic fixed point principle used in both inversion operations. -/
noncomputable section
namespace KAM.I.Newton
open Strip Filter Topology

variable {S : Set ℂ} {r R : ℝ} {f : ℂ → Strip.Seq}

theorem hol_fixed (ho : IsOpen S) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (T : ℂ → Strip.Seq → Strip.Seq)
    (hp : ∀ g : ℂ → Strip.Seq, Hol S g → Bound S r R g →
      Hol S (fun z => T z (g z)) ∧ Bound S r R (fun z => T z (g z)))
    (hf : Bound S r R f)
    (hl : ∀ z ∈ S, ∀ y, Mem r y → size r y ≤ R →
      size r (f z - T z y) ≤ 1/2 * size r (f z - y)) :
    Hol S f := by
  let G : ℕ → ℂ → Strip.Seq := Nat.rec (fun _ => 0) (fun _ g z => T z (g z))
  have hg (n : ℕ) : Hol S (G n) ∧ Bound S r R (G n) := by
    induction n with
    | zero =>
      refine ⟨fun k => differentiableOn_const _,fun z _ => ⟨mem_zero r,?_⟩⟩
      exact (size_zero r).trans_le hR
    | succ n ih => exact hp _ ih.1 ih.2
  have he (z : ℂ) (hz : z ∈ S) (n : ℕ) :
      size r (f z - G n z) ≤ (1/2:ℝ)^n * R := by
    induction n with
    | zero =>
      change size r (f z - 0) ≤ _
      simpa using (hf z hz).2
    | succ n ih =>
      have h := (hg n).2 z hz
      exact (hl z hz _ h.1 h.2).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
          (by rw [pow_succ]; ring))
  intro k
  have hu : TendstoUniformlyOn (fun n z => G n z k) (fun z => f z k) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const R
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
    have hh := ((hf z hz).1.sub ((hg n).2 z hz).1).1.restrict hr
    have h := (hh.1.coeff k).trans (hh.2.trans (he z hz n))
    simpa [dist_eq_norm,mass] using h.trans_lt hn
  exact hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (hg n).1 k) ho

theorem hol_inverse {w : ℂ → Strip.Seq} (ho : IsOpen S) (hr : 0 < r) (hR : 0 ≤ R)
    (hw : Hol S w) (hb : Bound S (r+R) R w)
    (hd : Bound S (r+R) (1/2) (fun z => D (w z)))
    (hf : Bound S r R f) (he : ∀ z ∈ S, compose (w z) (f z) = f z) :
    Hol S f := by
  have h₁ : 0 < r/2 := by linarith
  have h₂ : r/2 ≤ r := by linarith
  have h₃ := hb.narrow (add_le_add_left h₂ R)
  have h₄ := hd.narrow (add_le_add_left h₂ R)
  have h₅ := hf.narrow h₂
  apply hol_fixed ho h₁.le hR (fun z => compose (w z)) _ h₅
  · intro z hz y hy hsy
    obtain ⟨hm,hs⟩ := h₅ z hz
    have h := compose_diff hm hy h₁.le hs hsy (h₃ z hz).1 (h₄ z hz).1
    rw [he z hz] at h
    exact h.trans (mul_le_mul_of_nonneg_right (h₄ z hz).2 (size_nonneg _ _))
  · intro g hg hgb
    refine ⟨hw.composed hg ho h₁ hb hgb hR (by linarith),?_⟩
    intro z hz
    obtain ⟨hm,hs⟩ := hgb z hz
    have hh := compose_on_ball h₁.le (h₃ z hz).1 hm hs
    exact ⟨hh.1,hh.2.trans (h₃ z hz).2⟩

end KAM.I.Newton
