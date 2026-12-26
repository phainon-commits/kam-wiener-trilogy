import KAM.III.ProfileSawJets

/-! The two small shifts in the preliminary displacement's coboundary. -/
noncomputable section
namespace KAM.III.Profile
open KAM.II.Packet
open scoped ContDiff

def symmetricDifference (d : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x+d)+f (x-d)-2*f x

theorem symmetricDifference_smooth {d : ℝ} {f : ℝ → ℝ} {n : ℕ∞}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (symmetricDifference d f) :=
  ((hf.comp (contDiff_id.add contDiff_const)).add
    (hf.comp (contDiff_id.sub contDiff_const))).sub (contDiff_const.mul hf)

theorem symmetricDifference_bound {f f' f'' : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hB : ∀ x, |f'' x| ≤ B) (d x : ℝ) :
    |symmetricDifference d f x| ≤ B*d^2 := by
  let g (y : ℝ) := f (y+d)-f y
  let g' (y : ℝ) := f' (y+d)-f' y
  have hg (y : ℝ) : HasDerivAt g (g' y) y := by
    exact ((hf (y+d)).comp_add_const y d).sub (hf y)
  have hB' (y : ℝ) : |g' y| ≤ B*|d| := derivative_variation f' f'' hf' B hB y d
  have h := derivative_variation g g' hg (B*|d|) hB' (x-d) d
  rw [show x-d+d=x by ring, mul_assoc,← pow_two (|d|),sq_abs] at h
  have he : g x-g (x-d)=symmetricDifference d f x := by
    unfold g symmetricDifference
    rw [show x-d+d=x by ring]
    ring
  rwa [he] at h

theorem symmetricDifference_iterated {f : ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m:ℕ∞) f)
    (d x : ℝ) :
    iteratedDeriv m (symmetricDifference d f) x =
      symmetricDifference d (iteratedDeriv m f) x := by
  have h₁ : ContDiffAt ℝ (m:ℕ∞) (fun y => f (y+d)) x :=
    (hf.comp (contDiff_id.add contDiff_const)).contDiffAt
  have h₂ : ContDiffAt ℝ (m:ℕ∞) (fun y => f (y-d)) x :=
    (hf.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have h₃ : ContDiffAt ℝ (m:ℕ∞) (fun y => (2:ℝ)*f y) x :=
    (contDiff_const.mul hf).contDiffAt
  unfold symmetricDifference
  rw [iteratedDeriv_fun_sub (h₁.add h₂) h₃,iteratedDeriv_fun_add h₁ h₂,
    iteratedDeriv_comp_add_const,iteratedDeriv_comp_sub_const,
    iteratedDeriv_const_mul_field]

theorem ramp_coboundary_jet_budget (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∀ d : ℝ, ∀ m ≤ N, ∀ x : ℝ,
        |iteratedDeriv m (symmetricDifference d (smoothSaw ε)) x| ≤
          C*ε⁻¹^(m+2)*d^2 := by
  obtain ⟨C,hC,hBound⟩ := smoothSaw_jet_budget (N+2)
  refine ⟨C,hC,?_⟩
  intro ε hε hε' d m hm x
  rw [symmetricDifference_iterated (smoothSaw_smooth hε _) d x]
  have hs : ContDiff ℝ ((m+2:ℕ):ℕ∞) (smoothSaw ε) := smoothSaw_smooth hε _
  have h₁ : Differentiable ℝ (iteratedDeriv m (smoothSaw ε)) :=
    hs.differentiable_iteratedDeriv m (by exact_mod_cast (show m < m+2 by omega))
  have h₂ : Differentiable ℝ (iteratedDeriv (m+1) (smoothSaw ε)) :=
    hs.differentiable_iteratedDeriv (m+1) (by exact_mod_cast (show m+1 < m+2 by omega))
  have hd₁ (x : ℝ) : HasDerivAt (iteratedDeriv m (smoothSaw ε))
      (iteratedDeriv (m+1) (smoothSaw ε) x) x := by
    rw [iteratedDeriv_succ]
    exact (h₁ x).hasDerivAt
  have hd₂ (x : ℝ) : HasDerivAt (iteratedDeriv (m+1) (smoothSaw ε))
      (iteratedDeriv (m+2) (smoothSaw ε) x) x := by
    have H : iteratedDeriv (m+2) (smoothSaw ε) = deriv (iteratedDeriv (m+1) (smoothSaw ε)) :=
      iteratedDeriv_succ
    rw [H]
    exact (h₂ x).hasDerivAt
  exact symmetricDifference_bound hd₁ hd₂ (hBound ε hε hε' (m+2) (by omega)) d x

end KAM.III.Profile
