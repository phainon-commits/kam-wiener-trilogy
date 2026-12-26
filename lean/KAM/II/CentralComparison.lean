import KAM.II.CentralDifference

/-! Large-column comparison and the finite-frequency cutoff. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def excessCost (r s K : ℝ) := (neighborFactor r s)^2+peakFactor r s*K

def transportCost (r s K B : ℝ) :=
  excessCost r s K + bandMass r s * (2*excessCost r s K+2*B^2) +
    (neighborFactor r s*B+broadFactor r s*K)

theorem excessCost_pos (r s : ℝ) {K : ℝ} (hk : 0 ≤ K) : 0 < excessCost r s K := by
  have := neighborFactor_pos r s
  have := peakFactor_pos r s
  unfold excessCost
  positivity

theorem transportCost_ge (r s : ℝ) {K B : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B) :
    excessCost r s K ≤ transportCost r s K B := by
  have := excessCost_pos r s hk
  have := bandMass_pos r s
  have := neighborFactor_pos r s
  have := broadFactor_pos r s
  unfold transportCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

variable {ω τ γ r s K B D t : ℝ} {N L : ℕ} {w : Window ω N} {f g : Strip.Seq}

namespace Window.Far

theorem cutoff_value (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (ht : 0 < t) (hk : 0 ≤ K)
    (hf : Localized L (K*t) f) (pf : Phase f) (hx : (w.xi (r-s) L)^2 ≤ t) :
    centralValue ω r s N L f ≤ 1+excessCost r s K*t := by
  apply (hl.absolute h hf (by positivity) pf).trans
  unfold excessCost
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (neighborFactor r s))]

theorem compare_value (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (ht : 0 < t) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hf : Localized L (K*t) f) (hg : Localized L (K*t) g) (pf : Phase f) (pg : Phase g)
    (hne : NearPhase f g D) (hm : w.xi (r-s) L*D ≤ B*t) :
    centralValue ω r s N L f ≤ max 1 (centralValue ω r s N L g)+transportCost r s K B*t := by
  have ht₁ := transportCost_ge r s hk hb
  have he := excessCost_pos r s hk
  have ht₂ := he.trans_le ht₁
  rcases le_or_gt (centralValue ω r s N L f) 1 with hu|hu
  · exact hu.trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  rcases le_total ((w.xi (r-s) L)^2) t with hx|hx
  · exact (hl.cutoff_value h ht hk hf pf hx).trans
      (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right ht₁ ht.le))
  obtain ⟨a,ha⟩ := hl.anchor h pf hu
  have hdef : 1-‖f a‖ ≤ 2*excessCost r s K*(w.xi (r-s) L)^2 := by
    have hh := ha.mass hl h hf (by positivity) pf
    unfold excessCost
    linarith only [hh,hu,mul_le_mul_of_nonneg_left hx
      (mul_nonneg (peakFactor_pos r s).le hk)]
  have hD := (norm_nonneg _).trans (hne 0)
  have hd := hne.deficit pf pg a ht hx hdef (mul_nonneg (hl.xi_pos h).le hD) hm
  have hv := ha.variation hl h (by positivity) hf hg pf pg hne (by positivity) hd
  rw [← sub_le_iff_le_add']
  apply le_trans (sub_le_sub_left (le_max_right _ _) _)
  apply hv.trans
  unfold transportCost
  linarith only [mul_le_mul_of_nonneg_left hm (neighborFactor_pos r s).le,mul_pos he ht]

end Window.Far
end KAM.II
