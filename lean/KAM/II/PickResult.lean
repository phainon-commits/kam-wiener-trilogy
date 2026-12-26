import KAM.II.PickLaw
import KAM.II.PickEstimate
import KAM.II.PureUpper
import KAM.II.PureLower
import KAM.II.PrefixTheorem

/-! Genuine single-frequency backgrounds, with uniform constants. -/
noncomputable section
namespace KAM.II
open I I.Strip
open Wiener (X proj)

theorem pure_laws {τ γ r s : ℝ} (hτ : 1 ≤ τ) (hg : 0 < γ)
    (hr : 2*τ+1 ≤ r) (hs : 0 ≤ s) :
    ∃ η U D : ℝ, 0 < η ∧ 0 < U ∧ 0 < D ∧ ∀ {ω : ℝ}, Assumptions ω τ γ r s →
      ∀ {t : ℝ}, 0 < t → t ≤ η → PureLaws ω r s t U D := by
  obtain ⟨C,_,hsml,hreg⟩ := common_regime hτ hg r
  obtain ⟨η₁,U,h₁,hU,hup⟩ := Pure.qmass_uniform hτ hg hr hs
  obtain ⟨η₂,c,D,h₂,hc,hD,hreverse⟩ := Pure.reverse_mass_uniform hτ hg hr hs
  have hc' := Pick.tailCap_pos hc hD hg
  refine ⟨min η₁ (min η₂ (min (Shell.small τ C r) (Pick.tailCap c D γ))),
    U,10*(6/c),by positivity,hU,by positivity,?_⟩
  intro ω h t ht hsmall
  obtain ⟨ht₁,ht'⟩ := le_min_iff.mp hsmall
  obtain ⟨ht₂,ht''⟩ := le_min_iff.mp ht'
  obtain ⟨hts,htt⟩ := le_min_iff.mp ht''
  constructor
  · intro q P L g hq hp ho hn
    obtain ⟨z,hz,he⟩ := ho.pair hq
    have hx := hup h q P L hq hp ‖g‖ t (norm_nonneg _) hn ht₁ z hz
    rw [← he] at hx
    exact hx
  intro k q P hq hk hp hpk
  let F := fun L : ℕ => transported ω r s L (halfInput t q)
  have hn := half_norm ht hq
  have ht₃ : t/2 ≤ t := by linarith
  have hv := (finite_prefix (hreg h) h.irr h.out hq
    (hn.le.trans (ht₃.trans hts)) (half_proj t hq le_rfl)).1.mem
  have hmem (L : ℕ) : Mem 0 (F L) :=
    (carrier_axis hv (Jet.unpack_real _ _).2 (by positivity) L).1
  have hgp := Nat.gcd_le_right q hp
  have hgp' := Nat.gcd_pos_of_pos_right q hp
  apply Pick.average (F := F) hp hpk hgp' hgp (fun L _ => hmem L)
    (show 0 ≤ 6/c by positivity) (Real.sqrt_nonneg _)
  intro i hl hu hd
  obtain ⟨ψ,d,hd₁,hd₂,hper,hb,_,hm,hback⟩ :=
    hreverse h q i hq (by omega) (t/2) (by positivity) (ht₃.trans ht₂)
  exact Pick.row hq hk hl hu hd (Pure.strength_nonneg ω r q)
    (Pure.strength_bound hg h.divisor hr hq) hg hc hD ht htt hd₁ hd₂ hper hb hm
      (show Pick.Backward q i ψ F from hback)

end KAM.II
