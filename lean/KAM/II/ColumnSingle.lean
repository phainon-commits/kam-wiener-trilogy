import KAM.II.ColumnSource

/-! Strip control uniform through the closed small ball. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {J : ℝ}

theorem column_each (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hH : proj L H = H) (hc : SingleCost ω ((1/128:ℝ)/L) J) :
    let v := Jet.unpack s (column ω r s f H)
    Mem ((1/64:ℝ)/L) v ∧ size ((1/64:ℝ)/L) v ≤ 120*J^2*size (2/L) (Jet.unpack r H) := by
  let ρ := (1/32:ℝ)/L
  let σ := (1/128:ℝ)/L
  have hl : (1:ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have hr : 0 < ρ := by unfold ρ; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have h₁ : 2*σ < ρ := by
    unfold σ ρ
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have h₂ : ρ ≤ 1 := by
    unfold ρ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₃ : 2*ρ ≤ 1/L := by
    unfold ρ
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have he : (1/64:ℝ)/L = ρ-σ-σ := by unfold ρ σ; ring
  have h₄ : (1/64:ℝ)/L ≤ ρ := by rw [he]; linarith
  have hu := (finite_prefix h hw hs hL hf hp).1
  obtain ⟨b,hb,hb',hinv,hn,_⟩ := slope_reciprocal_small ω hr.le hu.deriv hu.small
  have hv : RealSeq (axis ω r s f) := (Jet.unpack_real _ _).2
  have hp₀ := source_pair hu hu hv hv hr h₃ (by positivity) (force_of_proj r hH)
  have ha := slope_pair hu.deriv hu.deriv hu.small hu.small (le_refl _)
  have hp₁ : Pair ρ 2 (size ρ (b-b)) b b := ⟨hb,hb,hb',hb',le_rfl⟩
  have hh := response_pair ha hp₁ hn hn hp₀ h.dio h.tau h.gamma hσ h₁ h₂ hc
  dsimp only
  rw [column_jacobi h hw hs hL hf hp hH (hb.restrict h₄).1 hinv hn,he]
  exact ⟨hh.left,hh.fst⟩

theorem axis_weight (hs : 0 ≤ s) (hL : 0 < L)
    (hv : Mem ((1/64:ℝ)/L) (Jet.unpack s f)) :
    ‖f‖ ≤ Shell.conversion s * (4*(L:ℝ))^s * size ((1/64:ℝ)/L) (Jet.unpack s f) := by
  rw [show (1/64:ℝ)/L = Shell.radius (4*L) by unfold Shell.radius; ring] at hv ⊢
  rw [Jet.unpack_norm s]
  exact (Shell.poly_weight hs (by positivity) hv (Jet.unpack_real s f).1).2

end KAM.II
