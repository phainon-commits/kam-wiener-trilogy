import KAM.II.ColumnFinite

/-! A difference of lifts controls the normalized column on a
narrower strip. Both means and the inverse multiplier vary. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {g : X} {J : ℝ}

theorem column_gap (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L)
    (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hg : ‖g‖ ≤ Shell.small τ C r) (hq : proj L g = g)
    (hH : proj L H = H) (hc : SingleCost ω ((1/512:ℝ)/L) J) :
    let v := Jet.unpack s (column ω r s f H - column ω r s g H)
    Mem ((1/256:ℝ)/L) v ∧ size ((1/256:ℝ)/L) v ≤
      635000*J^2*size (2/L) (Jet.unpack r H)*L*
      size ((1/64:ℝ)/L) (axis ω r s f - axis ω r s g) := by
  let ρ := (1/128:ℝ)/L
  let σ := (1/512:ℝ)/L
  let R := (1/64:ℝ)/L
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
  have hR : ρ ≤ R := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hR' : R ≤ (1/32:ℝ)/L := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hu := shrink_solution (finite_prefix h hw hs hL hf hp).1 hR'
  have hv := shrink_solution (finite_prefix h hw hs hL hg hq).1 hR'
  obtain ⟨a,ha,ha',ha₁,ha₂,_⟩ :=
    slope_reciprocal_small ω (hr.le.trans hR) hu.deriv hu.small
  obtain ⟨b,hb,hb',hb₁,hb₂,_⟩ :=
    slope_reciprocal_small ω (hr.le.trans hR) hv.deriv hv.small
  have hu' := shrink_solution hu hR
  have hv' := shrink_solution hv hR
  have hd := ((hu.mem.sub hv.mem).1.derivative hr).2
  rw [show R-ρ = ρ by unfold R ρ; ring,show ρ⁻¹ = 128 * (L:ℝ) by
    unfold ρ; rw [inv_div]; ring] at hd
  have h₄ := slope_pair hu'.deriv hv'.deriv hu'.small hv'.small hd
  have h₅ := (h₄.jacobi ω hr.le).reciprocal hr.le (ha.restrict hR).1 (hb.restrict hR).1
    ((ha.restrict hR).2.trans ha') ((hb.restrict hR).2.trans hb') ha₁ hb₁
  have h₆ := source_pair hu' hv' (Jet.unpack_real _ _).2 (Jet.unpack_real _ _).2
    hr h₃ (by positivity) (force_of_proj r hH)
  have h₇ := response_pair h₄ h₅ ha₂ hb₂ h₆ h.dio h.tau h.gamma hσ h₁ h₂ hc
  have h₈ := ((hu.mem.sub hv.mem).1.restrict hR).2
  dsimp only
  rw [map_sub,column_jacobi h hw hs hL hf hp hH ha ha₁ ha₂,
    column_jacobi h hw hs hL hg hq hH hb hb₁ hb₂,
    show (1/256:ℝ)/L = ρ-σ-σ by unfold ρ σ; ring]
  refine ⟨(h₇.left.sub h₇.right).1,h₇.gap.trans ?_⟩
  apply le_trans (b := J^2 * (160 * (128 * L * size R (axis ω r s f - axis ω r s g)) *
    size (2/L) (Jet.unpack r H) +
    300 * (4 * (4 * (128 * L * size R (axis ω r s f - axis ω r s g)))) *
    size (2/L) (Jet.unpack r H) +
    120 * (L * size (2/L) (Jet.unpack r H) * size R (axis ω r s f - axis ω r s g))))
  · have hn := size_nonneg (2/L) (Jet.unpack r H)
    gcongr
  · unfold R
    apply le_of_eq
    ring

end KAM.II
