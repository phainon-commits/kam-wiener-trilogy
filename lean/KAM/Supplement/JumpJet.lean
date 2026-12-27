import KAM.Supplement.JumpIncrement

/-! The physical displacement and two derivative comparisons for every admissible observation. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


/-- All three bounds are in the Wiener norm and in particular control the uniform norm. -/
def jetComparison (ω : ℝ) (P : ℕ) (K : ℝ) (G : X) : Prop :=
  let N := cut P
  let u := axis ω r 0 (proj N G)
  let F := Jet.unpack r (proj N G)
  let E₁ := D (u-flat ω F)
  let E₂ := D (edgeDifference ω u-solveMinus ω F)
  (Mem 0 u ∧ size 0 u ≤ K*jetA ω G N) ∧
  (Mem 0 E₁ ∧ size 0 E₁ ≤ K*(P:ℝ)^(0.491:ℝ)*jetA ω G N) ∧
  (Mem 0 E₂ ∧ size 0 E₂ ≤ K*rad P*jetC ω G N)

/-- Uniform jet estimates, including the remainder of each individual pair. -/
theorem jetlemma {hw : Irrational ω} (h : WidePairs hw) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (h.P j) →
      jetComparison ω (h.P j) K G ∧ pairIncrement ω (h.P j) (h.Q j) L G := by
  obtain ⟨n,k,hk⟩ := h.exists_ready_aligned
  obtain ⟨C,_,_,hr⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) k.γ_pos r
  obtain ⟨K,hK,h₁⟩ := physicalJetsR k (hr k.data)
  obtain ⟨L,hL,h₂⟩ := pair_increment_ready k (hr k.data)
  refine ⟨K,L,hK,hL,(WidePairs.drop_eventually_iff n _).mp ?_⟩
  filter_upwards [h₁,h₂] with j hj hl
  obtain ⟨_,_,_,hp,hq⟩ := hk j
  rw [← hp,← hq]
  exact fun G hg => ⟨hj G hg,hl G hg⟩

end KAM.Supplement
