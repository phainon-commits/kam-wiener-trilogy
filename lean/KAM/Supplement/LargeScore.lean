import KAM.Supplement.LargeCarrier
import KAM.Supplement.SampleGap
import KAM.Supplement.JetTheorem

/-! Uniform gap for a physical row in the large-displacement regime. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

theorem sample_from_large {K : ℝ} {s : ℕ} (ht : carrierTest s P K)
    (he : (P:ℝ)^(-0.002:ℝ) ≤ 1/2) (h : SlopeWindow ω P Q N)
    {L : ℕ} (hl : (Q:ℝ)/2 ≤ (L:ℝ)) (hg : ‖G‖ ≤ rad P) (hf : few P s G)
    (hn : proj N G = G) (ha : (P:ℝ)^(-1.147:ℝ) ≤ jetA ω G N)
    {u : Strip.Seq} (hu : Mem 0 u) (hr : RealSeq u)
    (h₁ : let E := D (u - flat ω (Jet.unpack r G))
          Mem 0 E ∧ size 0 E ≤ K*(P:ℝ)^(0.491:ℝ)*jetA ω G N)
    (h₂ : let E := D (edgeDifference ω u - solveMinus ω (Jet.unpack r G))
          Mem 0 E ∧ size 0 E ≤ K*rad P*jetC ω G N) :
    sampleScore P Q L u < W := by
  have hsub (f g : Strip.Seq) : D (f-g) = D f - D g := by
    funext i
    simp [D,Coeff.diagonal_apply,mul_sub]
  refine sampled_dichotomy hu hr (Nat.one_le_cast.mp h.large) Q ω ?_
  rcases le_total ((P:ℝ)^(0.493:ℝ) * jetA ω G N) (jetB ω G N) with hb|hb
  · left
    dsimp only at h₁
    rw [hsub, mul_assoc K] at h₁
    exact ht h (flat_ready h hg ha hb) hl hf hn hu hr h₁.1 h₁.2
  · right
    dsimp only at h₂
    rw [hsub, mul_assoc K] at h₂
    exact ht h (edge_ready h hg ha he hb) hl hf hn ((hu.translate_bound ω).1.sub hu).1
      ((hr.translated ω).minus hr) h₂.1 h₂.2 L

theorem sample_large_upper {C : ℝ} {hw : Irrational ω} (sp : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (s : ℕ) :
    ∀ᶠ j in atTop, ∀ (G : X) (L : ℕ),
      (sp.Q j:ℝ)/2 ≤ L → ‖G‖ ≤ rad (sp.P j) → few (sp.P j) s G →
      proj (cut (sp.P j)) G = G →
      (sp.P j:ℝ)^(-1.147:ℝ) ≤ jetA ω G (cut (sp.P j)) →
      sampleScore (sp.P j) (sp.Q j) L (axis ω r 0 G) < W := by
  obtain ⟨K,hk,hphys⟩ := physicalJets sp reg
  have he := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.002)).comp
    (Flow.p_top sp)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [hphys,slope_window sp,he,(Flow.p_top sp).eventually
    (carrier_test s hk.le)] with j hj h he ht
  intro G L hl hg hf hn ha
  have hh := hj G hg
  simp only [hn] at hh
  exact sample_from_large (ht (sp.P j) rfl) he.le h hl hg hf hn ha
    hh.1.1 (Jet.unpack_real _ _).2 hh.2.1 hh.2.2

end KAM.Supplement
