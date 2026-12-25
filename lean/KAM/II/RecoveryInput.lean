import KAM.II.RecoveryPrefix
import KAM.II.RecoveryUniform

/-! Input lemmas for the prefix solution: at finite forces one only needs
directional derivatives, not differentiability as a map on the full ball. -/
namespace KAM.II.Recovery
open Filter

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P : ℕ → X →L[ℝ] X} {N : ℕ} {H : I → X} {L : I → ℕ}
  {u : X → Y} {v : X → I → Y} {t ρ E C : ℝ} {ok : X → Prop}

theorem Prefix.tests (s : Prefix P N H L) (ht : 0 < t) (ho : ok 0)
    (hb : ∃ R, ∀ f, ‖f‖ ≤ t → ‖u f‖ ≤ R)
    (hr : ρ = ⨆ i, ‖v 0 i‖) (he : 0 ≤ E)
    (der : ∀ i x, ‖x‖ ≤ t → P (L i) x = x →
      HasDerivAt (fun y : ℝ => u (x + y • H i)) (v x i) 0)
    (single : ∀ g, observed (P N) ok t g → ∀ i z, |z| ≤ t-‖g‖ →
      ‖v (g+z • H i) i - v g i‖ ≤ E) :
    Tests u (P N) ok H v t ρ E := by
  obtain ⟨R,hR⟩ := hb
  refine ⟨ht,ho,s.nest N N le_rfl,s.contract N,⟨R,fun f hf => hR f hf.1⟩,hr,he,
    s.unit,s.low,?_,fun g hg i z hz => single g hg i z (abs_le.mpr hz)⟩
  intro g hg i z hz
  have hf := (hidden_feasible hg (s.unit i) (s.low i) (abs_le.mpr hz)).1
  have hp : P (L i) g = g := by
    have h := s.embed N (L i) (s.freq i).le g
    rw [hg.2.2] at h
    exact h
  have hd := der i _ hf.1 (by rw [map_add,map_smul,hp,s.high])
  exact (shift_deriv hd).hasDerivWithinAt

theorem Prefix.recovery [Nonempty I] (s : Prefix P N H L) (ht : 0 < t) (ho : ok 0)
    (hb : ∃ R, ∀ f, ‖f‖ ≤ t → ‖u f‖ ≤ R)
    (hr : ρ = ⨆ i, ‖v 0 i‖) (he : 0 ≤ C*t*ρ)
    (der : ∀ i x, ‖x‖ ≤ t → P (L i) x = x →
      HasDerivAt (fun y : ℝ => u (x + y • H i)) (v x i) 0)
    (single : ∀ g, observed (P N) ok t g → ∀ i z, |z| ≤ t-‖g‖ →
      ‖v (g+z • H i) i - v g i‖ ≤ C*t*ρ)
    (cmp : ∀ i x, ‖x‖ ≤ t → P (L i) x = x → ok (P N x) →
      ‖v x i‖ ≤ max ρ ‖v (P N x) i‖ + C*t*ρ)
    (lim : ∀ f, ‖f‖ ≤ t → Tendsto (fun j => u (P j f)) atTop (nhds (u f))) :
    t*Lambda v (P N) ok t - C*t^2*ρ ≤ J u (P N) ok t ∧
    J u (P N) ok t ≤ B u (P N) ok t ∧ B u (P N) ok t ≤ t*Lambda v (P N) ok t + C*t^2*ρ :=
  uniform (s.tests ht ho hb hr he der single)
    (fun f hf => s.path der cmp f hf (lim f hf.1))

end KAM.II.Recovery
