import KAM.I.WaveSingle
import KAM.I.WaveSuperposition
import KAM.I.WaveSpec

/-! The normalized response on one Fourier shell. The constant is stated
before the rotation, scale, lift, and active set are chosen. -/
noncomputable section
namespace KAM.I.Strip

variable {ω A c C₁ C₂ s : ℝ}

theorem wave_family (hω : Irrational ω) (h : BddAbove (Set.range (K ω A)))
    (hc : 0 < c) (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hs : 0 ≤ s) :
    WaveEstimate ω A c C₁ C₂ s := by
  refine ⟨wavePrice A c C₁ C₂ s,wavePrice_pos (le_trans (by norm_num) (K_exponent hω h))
    hc h₁ h₂ hs,?_⟩
  intro ν L hv hL u b G hu hd hs₁ hs₂ hb hb' hn hb₀ hG t ht v
  have hband : Band ω A ν L (c/3) := ⟨hω,h,hv,hL,by positivity⟩
  have ht' : Jet.Supported t G := fun i hi => Classical.byContradiction fun hp => hi (ht i hp)
  have hr : 0 ≤ c/L-c/3/L-c/3/L := by
    rw [show c/L-c/3/L-c/3/L = c/3/L by ring]
    exact hband.shift.le
  have hv' : v = ∑ p ∈ t, G p • JacobiResponse ω u b (carrier p u) := by
    unfold v
    rw [Jet.compose_sum ht',(hband.response_sum hr hu hd hb G t).2]
  rw [hv']
  apply weighted_packet (fun p => JacobiResponse ω u b (carrier p u))
  intro p hp
  obtain ⟨hpl,hpu,he⟩ := hG p hp
  exact hband.wave hc h₁ h₂ hs hpl hpu hu hd hs₁ hs₂ hb hb' hn hb₀ he

/-- Single-wave response for the canonical reciprocal. Complex lifts are
allowed and the equation for the background lift is not needed here. -/
theorem single_wave (hA : 0 ≤ A) (hc : 0 < c)
    (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hs : 0 ≤ s) :
    ∃ W : ℝ, 0 < W ∧ ∀ ω : ℝ, Irrational ω → BddAbove (Set.range (K ω A)) →
      ∀ ν L : ℝ, 1 ≤ ν → ν ≤ L → ∀ u : Seq, Mem (c/L) u → Mem (c/L) (D u) →
      size (c/L) (D u) ≤ min (1/16) (C₁/ν) →
      ∃ b, Mem (c/L) b ∧ conv (Newton.jacobi ω u) b = unit ∧ 1/2 ≤ ‖b 0‖ ∧
        ∀ p : ℤ, L/2 ≤ |(p:ℝ)| → |(p:ℝ)| ≤ L →
          (∀ z : ℂ, |z.im| < c/L → ‖wave p (eval u z)‖ ≤ C₂) →
          let v := JacobiResponse ω u b (carrier p u)
          Wiener.Mem (Wiener.weight s) v ∧
          Wiener.size (Wiener.weight s) v ≤ W * L^(s+A) * phi ω A ν := by
  refine ⟨wavePrice A c C₁ C₂ s,wavePrice_pos hA hc h₁ h₂ hs,?_⟩
  intro ω hω h ν L hv hL u hu hd hm
  have hband : Band ω A ν L (c/3) := ⟨hω,h,hv,hL,by positivity⟩
  obtain ⟨ha,ha'⟩ := le_min_iff.mp hm
  obtain ⟨b,hb,hb',hi,hn,hb₀⟩ :=
    slope_reciprocal_small ω (div_pos hc hband.Lpos).le hd ha
  exact ⟨b,hb,hi,hn,fun _ hp hq he => hband.wave hc h₁ h₂ hs hp hq hu hd ha ha' hb hb' hn hb₀ he⟩

end KAM.I.Strip
