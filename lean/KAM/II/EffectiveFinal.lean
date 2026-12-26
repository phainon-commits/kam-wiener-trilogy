import KAM.II.EffectiveScoreCost
import KAM.II.EffectiveSearch

/-! Paper II, finite evaluation. The search is followed by a straight-line
program specialized to the discrete sizes N, m and W. Only at the endpoint
is the real input R present in its initial register bank. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
variable {W m N : ℕ} {τ r s : ℝ}

def Computed (τ r s : ℝ) (N m W B : ℕ) : Prop :=
  ∃ n, Cost (exponents r s) (inputs τ r s) n
    (fun p => (answer p.ω τ r s N m W p.t p.R:ℂ)) ∧
    searchCost N + 32*n ≤ W^(B*(m+1))

theorem computed (hw : 2 ≤ W) (hn : N+1 ≤ W) (hm : m ≤ N) (ha : 2*τ ≤ r-s) :
    Computed τ r s N m W (exponent τ r s + 12) := by
  let d := exponent τ r s*(m+1)
  refine ⟨W^d,answer_cost hw hn hm ha,?_⟩
  have hb : 32*W^d ≤ W^(5+d) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 5)
  refine ((Nat.add_le_add (search_le hw hn) hb).trans (combine hw _ _)).trans ?_
  apply bands hw
  rw [add_mul]
  unfold d
  omega

end KAM.II.Effective.Arithmetic

namespace KAM.II
open Effective Effective.Arithmetic
variable {ω τ γ r s : ℝ}

/-- Uniform constants for all observation cutoffs, radii, rotations in the
given class, and all sparsity levels. The sparse size is capped at N. -/
theorem th_effective (htau : 1 ≤ τ) (hg : 0 < γ) (hs : 0 ≤ s) (r : ℝ) :
    ∃ (B : ℕ) (E T : ℝ), 0 < E ∧ 0 < T ∧
      ∀ {ω : ℝ} (a : Assumptions ω τ γ r s) (N m : ℕ) {t R : ℝ}, 0 < t → t ≤ T →
      (r-s = 2*τ → R = rho ω (r-s) N) →
      let W := (chosen a.irr N).W t
      Computed τ r s N N W B ∧
      Precision ω r s N (fun _ => True) t (answer ω τ r s N N W t R) E ∧
      Computed τ r s N (min N m) W B ∧
      Precision ω r s N (Sparse m) t (answer ω τ r s N (min N m) W t R) E := by
  obtain ⟨E,T,he,ht,ht',hu⟩ := uniform_accuracy (zero_le_one.trans htau) hg hs r
  refine ⟨exponent τ r s+12,E,T,he,ht,?_⟩
  intro ω a N m t R h h' hR
  let w := chosen a.irr N
  have hn := w.W_N h (h'.trans ht')
  exact ⟨computed (w.W_ge t) hn le_rfl a.gap,hu a w h h' hR (all_match N),
    computed (w.W_ge t) hn (min_le_left _ _) a.gap,hu a w h h' hR (sparse_match N m)⟩

end KAM.II
