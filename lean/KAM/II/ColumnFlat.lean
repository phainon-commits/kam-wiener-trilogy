import KAM.II.ColumnCost
import KAM.II.ColumnTransport
import KAM.II.ActualColumn

/-! Flattening the three multipliers and both scalar mean corrections. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {ρ J σ M : ℝ} {u v b g : Strip.Seq}


def flat (ω : ℝ) (g : Strip.Seq) := inverse false ω (inverse true ω g)

theorem flat_norm (ω : ℝ) (g : Strip.Seq) (i : ℤ) :
    ‖flat ω g i‖ = ((chord ω i)⁻¹)^2 * ‖g i‖ := by
  unfold flat
  by_cases hi : i = 0
  · simp [hi,chord,symbol]
  rw [inverse_norm _ _ _ hi,inverse_norm _ _ _ hi]
  ring

theorem flat_strip (h : Shell.Regime ω τ γ C r) (hσ : 0 < σ) (hρ : 2*σ < ρ) (hr : ρ ≤ 1)
    (hc : SingleCost ω σ J) (hg : Mem ρ g) (hb : SupBound ρ M g) :
    Mem (ρ-σ-σ) (flat ω g) ∧ size (ρ-σ-σ) (flat ω g) ≤ J^2*M := by
  have hh : SupPair ρ M 0 g g := ⟨hg,hg,hb,hb,by simp [SupBound,eval]⟩
  have h₁ := (hh.inverse h.dio h.tau h.gamma hσ (by linarith) hr hc).2
  have h₂ := (h₁.toSup.inverse h.dio h.tau h.gamma hσ (by linarith) (by linarith) hc).1
  exact ⟨h₂.left,h₂.fst.trans_eq (by ring)⟩

theorem flat_error (h : Shell.Regime ω τ γ C r) (hσ : 0 < σ) (hρ : 2*σ < ρ) (hr : ρ ≤ 1)
    (hc : SingleCost ω σ J) (hg : Mem ρ g) (hb : SupBound ρ M g)
    (hd : Mem ρ (D u)) (hs : size ρ (D u) ≤ 1/16)
    (hm : Mem ρ b) (hk : size ρ b ≤ 2) (hn : 1/2 ≤ ‖b 0‖)
    (he : size ρ (b-unit) ≤ 6 * size ρ (D u)) :
    Mem (ρ-σ-σ) (JacobiResponse ω u b g - flat ω g) ∧
      size (ρ-σ-σ) (JacobiResponse ω u b g - flat ω g) ≤ 1960 * J^2 * M * size ρ (D u) := by
  have hh : SupPair ρ M 0 g g := ⟨hg,hg,hb,hb,by simp [SupBound,eval]⟩
  have hu : Pair ρ 2 (size ρ (D u)) (Newton.slope u) (Newton.slope 0) := by
    rw [show Newton.slope 0 = unit by
      rw [Newton.slope,show D 0 = 0 from map_zero (Coeff.diagonal mode),add_zero]]
    refine ⟨mem_slope hd,unit_mem _,slope_size hd hs,by rw [unit_size]; norm_num,?_⟩
    rw [Newton.slope,add_sub_cancel_left]
  have ha : Pair ρ 2 (6 * size ρ (D u)) b unit :=
    ⟨hm,unit_mem _,hk,by rw [unit_size]; norm_num,he⟩
  have ht := response_pair hu ha hn (by rw [unit_at_zero,norm_one]; norm_num)
    hh h.dio h.tau h.gamma hσ hρ hr hc
  rw [flat_response] at ht
  exact ⟨(ht.left.sub ht.right).1,ht.gap.trans_eq (by ring)⟩

end KAM.II
