import KAM.Supplement.BandPhysicalR

/-! Uniform extraction of the retained physical modes, including degree zero. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}


open KAM.III.Profile

/-- The coefficient formula is given by band_physical_coefficient.
The scalar b 0 is the mean of the physical reciprocal. -/
def extractionAt (ω : ℝ) (P Q d : ℕ) (K : ℝ) (G : X) : Prop :=
  let H := ⌊(P:ℝ)^(0.98:ℝ)⌋₊
  let v := axis ω r 0 (proj H G)
  let F := Jet.unpack r (G-proj H G)
  ∃ b : Strip.Seq, Mem ((1/64:ℝ)/H) b ∧ conv (jacobi ω v) b = unit ∧
    let E := axis ω r 0 G - (v+conv (Newton.slope v) (bandPhysicalDisplacement ω P d v b F))
    Mem 0 E ∧ (Q:ℝ)*size 0 E ≤ K*(P:ℝ)^(-0.2276:ℝ)

/-- The error after multiplication by Q has a common majorant tending to zero. -/
theorem extractlemma {hw : Irrational ω} (h : WidePairs hw) (d : ℕ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      Tendsto (fun j => K*(h.P j:ℝ)^(-0.2276:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ m : ℕ,
        (m:ℝ) ≤ ((d:ℝ)+1)*h.P j-C*rad (h.P j)*h.P j →
        ∀ G : X, ‖G‖ ≤ rad (h.P j) → band m G → extractionAt ω (h.P j) (h.Q j) d K G := by
  obtain ⟨n,k,hk⟩ := h.exists_ready_aligned
  obtain ⟨_,_,_,hr⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) k.γ_pos r
  obtain ⟨C,K,hC,hK,hb⟩ := band_physicalR k (hr k.data) d
  refine ⟨C,K,hC,hK,?_,(WidePairs.drop_eventually_iff n _).mp ?_⟩
  · simpa only [mul_zero,Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.2276)).comp h.p_top).const_mul K)
  filter_upwards [hb] with j hj
  obtain ⟨_,_,_,hp,hq⟩ := hk j
  rw [← hp,← hq]
  intro m hm G hg ho
  have hQ : 0 < k.Q j := ReadyPairs.den_pos hw _
  have h₂ : (k.Q j:ℝ) ≤ 2*(k.Q j:ℝ) :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  obtain ⟨b,hmem,hi,_,_,_,_,he⟩ := hj m hm G (k.Q j) hQ h₂ hg ho
  exact ⟨b,hmem,hi,he⟩

end KAM.Supplement
