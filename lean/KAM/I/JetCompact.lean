import KAM.I.JetTailNorm
import KAM.I.WienerCompact

/-! Uniform Fourier tails characterize compactness of the entire
polynomial image of the closed unit ball. -/
noncomputable section
namespace KAM.I.Jet
open Strip Grid Filter Topology
open Wiener (X proj)

variable {ω r s B : ℝ} {n : ℕ} {Q : X → X}

theorem Extends.compact_iff (hQ : Extends ω r s (n+1) Q)
    (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hB : ∀ x, ‖x‖ ≤ 1 → ‖Q x‖ ≤ B) (ht : TailBound ω r s n Q) :
    IsCompact (closure (Q '' {x | ‖x‖ ≤ 1})) ↔
      Tendsto (Envelope.H n (K ω (r-s))) atTop (𝓝 0) := by
  obtain ⟨l,hl,hlow⟩ := hQ.lower_tail hw hr hs
  obtain ⟨C,hC,hup⟩ := ht
  rw [Wiener.compact_image_ball_iff hB,Metric.tendsto_nhds]
  have hp (q : ℕ) : 0 ≤ Envelope.H n (K ω (r-s)) q :=
    mul_nonneg (by positivity) (K_nonneg _ _ _)
  constructor
  · intro hc ε hε
    obtain ⟨N,hN⟩ := hc (l * ε / 2) (by positivity)
    filter_upwards [eventually_gt_atTop N] with q hq
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hp q)]
    obtain ⟨x,hx,_,_,he⟩ := hlow N q hq
    have hh := he.trans (hN x hx)
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith [mul_pos hl hε]
  · intro hc ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hc (ε/C) (by positivity))
    refine ⟨N,fun f hf => (hup N f hf).2.trans ?_⟩
    unfold beyond
    apply Envelope.scaled_sup_le hC
    intro q
    split
    · rename_i hq
      have he := hN q hq.le
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (hp q),lt_div_iff₀' hC] at he
      exact he.le
    · rw [mul_zero]
      exact hε.le

end KAM.I.Jet
