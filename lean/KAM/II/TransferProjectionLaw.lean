import KAM.II.TransferAssembly
import KAM.II.EffectiveBase

/-! Uniformity of the transfer. The single-mode base bound is the only
additional input to this assembly, isolated for independent verification. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

open Transfer

def ProjectionBase (τ γ r s : ℝ) : Prop :=
  ∃ t₀ B : ℝ, 0 < t₀ ∧ 0 < B ∧ ∀ {ω : ℝ}, Assumptions ω τ γ r s →
    ∀ {N : ℕ} (w : Window ω N) {t : ℝ}, 0 < t → t ≤ t₀ →
    ∀ (ok : X → Prop), (∀ g, Sparse 1 g → ok g) →
      t*w.envelope (r-s) t (w.baseWeight r) ≤ B*actualJ ω r s N ok t ∧
      w.envelope (r-s) t (w.baseWeight r) ≤ B*w.projection r s ok t

def ProjectionConclusion (τ γ r s : ℝ) : Prop :=
  ∃ t₀ R : ℝ, 0 < t₀ ∧ 0 < R ∧ ∀ {ω : ℝ}, Assumptions ω τ γ r s →
    ∀ {N : ℕ} (w : Window ω N) {t : ℝ}, 0 < t → t ≤ t₀ →
    ∀ (ok : X → Prop), (∀ g, Sparse 1 g → ok g) →
      t*w.projection r s ok t ≤ R*actualJ ω r s N ok t ∧
      actualJ ω r s N ok t ≤ actualB ω r s N ok t ∧
      actualB ω r s N ok t ≤ R*(t*w.projection r s ok t)

theorem th_proj_of_base (hτ : 1 ≤ τ) (hg : 0 < γ)
    (base : ProjectionBase τ γ r s) : ProjectionConclusion τ γ r s := by
  obtain ⟨C,_,hc,hreg⟩ := common_regime hτ hg r
  obtain ⟨t₀,B,ht₀,hB,hb⟩ := base
  have hd := Window.uniformCost_pos τ γ C r s
  have ha := comparison_pos τ γ r s
  have hq := threshold_positive τ γ C r s
  refine ⟨min t₀ (min (Shell.small τ C r) (min (threshold τ γ C r s)
    (min 1 (1 / Window.uniformCost τ γ C r s)))),
    comparison τ γ r s * (1+2*B),by positivity,by positivity,?_⟩
  intro ω a N w t ht hu ok ho
  simp only [le_min_iff] at hu
  obtain ⟨hu₀,hs,hq',h1,hD⟩ := hu
  have hx := hb a w ht hu₀ ok ho
  exact w.projection_assembly a (hreg a) ht hs hq' h1 (ho 0 (sparse_zero _))
    ((le_div_iff₀' hd).mp hD) hx.1 hx.2

end KAM.II
