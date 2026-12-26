import KAM.III.ProfileCertificateNumerical
import KAM.III.ProfileCertificateInfinite

/-! The numerical matrix proof applied to the full signed graph. -/
noncomputable section
namespace KAM.III.Profile.Certificate

theorem anchored_signed_graph (u : ℤ → ℂ) (h₀ : u 0 = 1) (h₁ : u 1 = 1)
    (hu : ∀ j, ‖u j‖ ≤ 1) : 0 ≤ ∑' v, fullEdge u v := by
  let d := fun j => u j-1
  have hd₀ : d 0=0 := by simp [d,h₀]
  have hd₁ : d 1=0 := by simp [d,h₁]
  have he : fullEdge d = fullEdge u := by
    funext v
    simp [fullEdge,d,show u v.1-1-(u v.2-1) = u v.1-u v.2 by ring]
  have hs : Summable (fullEdge d) := he.symm ▸ full_edges_summable u hu
  simpa only [he] using all_edges_nonneg rational_form_nonneg d hd₀ hd₁ hs

end KAM.III.Profile.Certificate
