import KAM.I.WaveLinear
import KAM.I.JacobiWave
import KAM.I.JetCompose

/-! Finite superposition with a single normalization and with absolute
control in the target Wiener space. -/
noncomputable section
namespace KAM.I.Strip

variable {ω A ν L d ρ s C : ℝ} {u b G : Seq} {t : Finset ℤ}

theorem carrier_terms (G u : Seq) (p : ℤ) : compTerm G u p = G p • carrier p u := by
  have hs : Jet.Supported {p} (spike p 1) := by
    intro i hi
    simp at hi
    simp [spike,hi]
  rw [carrier,Jet.compose_sum hs,Finset.sum_singleton]
  funext i
  simp [compTerm,spike_conv,spike]

theorem Band.response_sum (h : Band ω A ν L d) (hρ : 0 ≤ ρ-d/L-d/L)
    (hu : Mem ρ u) (hd : Mem ρ (D u)) (hb : Mem ρ b) (G : Seq) (t : Finset ℤ) :
    Mem ρ (∑ p ∈ t, compTerm G u p) ∧
      JacobiResponse ω u b (∑ p ∈ t, compTerm G u p) =
        ∑ p ∈ t, G p • JacobiResponse ω u b (carrier p u) := by
  have hp : 0 ≤ ρ := by linarith [h.shift]
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,response_zero]
    exact ⟨by unfold Mem mass; simp,rfl⟩
  | @insert p t hpt ih =>
    rw [Finset.sum_insert hpt,Finset.sum_insert hpt]
    have hm := (hu.comp_term hp G p).1
    refine ⟨(hm.add ih.1).1,?_⟩
    rw [h.response_add hρ hd hb hm ih.1,ih.2,carrier_terms G u p,response_scale]

theorem weighted_add {f g : Seq} (hf : Wiener.Mem (Wiener.weight s) f)
    (hg : Wiener.Mem (Wiener.weight s) g) :
    Wiener.Mem (Wiener.weight s) (f+g) ∧ Wiener.size (Wiener.weight s) (f+g) ≤
      Wiener.size (Wiener.weight s) f + Wiener.size (Wiener.weight s) g := by
  have he (i : ℤ) : Wiener.weight s i * ‖(f+g) i‖ ≤
      Wiener.weight s i * ‖f i‖ + Wiener.weight s i * ‖g i‖ := by
    rw [Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Wiener.weight_pos _ _).le
  unfold Wiener.Mem at hf hg
  have hm := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (Wiener.weight_pos _ i).le (norm_nonneg _)) he (hf.add hg)
  exact ⟨hm,(hm.tsum_le_tsum he (hf.add hg)).trans_eq (hf.tsum_add hg)⟩

theorem weighted_packet (F : ℤ → Seq) (G : Seq)
    (h : ∀ p, G p ≠ 0 → Wiener.Mem (Wiener.weight s) (F p) ∧
      Wiener.size (Wiener.weight s) (F p) ≤ C) (t : Finset ℤ) :
    Wiener.Mem (Wiener.weight s) (∑ p ∈ t, G p • F p) ∧
      Wiener.size (Wiener.weight s) (∑ p ∈ t, G p • F p) ≤ C * ∑ p ∈ t, ‖G p‖ := by
  have hh (p : ℤ) : Wiener.Mem (Wiener.weight s) (G p • F p) ∧
      Wiener.size (Wiener.weight s) (G p • F p) ≤ C * ‖G p‖ := by
    by_cases hp : G p = 0
    · simp [hp,Wiener.Mem,Wiener.size]
    obtain ⟨hm,hb⟩ := h p hp
    have he (i : ℤ) : Wiener.weight s i * ‖(G p • F p) i‖ =
        ‖G p‖ * (Wiener.weight s i * ‖F p i‖) := by
      rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_left_comm]
    unfold Wiener.Mem Wiener.size
    simp_rw [he,tsum_mul_left]
    exact ⟨Summable.mul_left _ hm,(mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq
      (mul_comm _ _)⟩
  induction t using Finset.induction_on with
  | empty => simp [Wiener.Mem,Wiener.size]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,mul_add]
    obtain ⟨hm,hb⟩ := weighted_add (hh i).1 ih.1
    exact ⟨hm,hb.trans (add_le_add (hh i).2 ih.2)⟩

end KAM.I.Strip
