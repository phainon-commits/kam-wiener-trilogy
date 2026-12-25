import KAM.I.CubicPhase
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FunProp

open Filter Asymptotics
open scoped Topology

namespace KAM.I.Cubic

/-- Regular coefficient obtained after removing the second-order zero. -/
noncomputable def centeredQuotient (y x : ℂ) : ℂ :=
  y*(x*(y-1)^2*(y^2+4*y+1)-2*(x-1)^2*y^2) /
    ((y-1)^2*(x*y-1)^2*(y-x)^2)

/-- Regular coefficient obtained after removing the first-order zero. -/
noncomputable def oddQuotient (y x : ℂ) : ℂ :=
  -x*(x+1)*y*(y^2-1) / ((x*y-1)^2*(y-x)^2)

theorem centeredQuotient_continuous (y : ℂ) (hy : y ≠ 1) :
    ContinuousAt (centeredQuotient y) 1 := by
  unfold centeredQuotient
  fun_prop (disch := simp [hy, sub_ne_zero])

theorem oddQuotient_continuous (y : ℂ) (hy : y ≠ 1) :
    ContinuousAt (oddQuotient y) 1 := by
  unfold oddQuotient
  fun_prop (disch := simp [hy, sub_ne_zero])

theorem shifted_nonzero_eventually (y : ℂ) (hy : y ≠ 1) :
    ∀ᶠ x : ℂ in 𝓝 1, x ≠ 0 ∧ x*y-1 ≠ 0 ∧ y-x ≠ 0 := by
  have h0 := (continuous_id.continuousAt (x := (1 : ℂ))).eventually_ne
    (show (1 : ℂ) ≠ 0 by norm_num)
  have hp : ContinuousAt (fun x : ℂ => x*y-1) 1 := by fun_prop
  have hm : ContinuousAt (fun x : ℂ => y-x) 1 := by fun_prop
  filter_upwards [h0, hp.eventually_ne (show (1:ℂ)*y-1 ≠ 0 by simpa [sub_ne_zero] using hy),
    hm.eventually_ne (sub_ne_zero.mpr hy)] with x hx hxp hxm
  exact ⟨hx,hxp,hxm⟩

/-- Second-order local vanishing of the centered combination, reversibly
derived from the exact rational centered factor. -/
theorem centered_bigO (y : ℂ) (hy : y ≠ 1) :
    (fun x : ℂ => 2*phaseWeight y-phaseWeight (x*y)-phaseWeight (y/x))
      =O[𝓝 1] (fun x => (x-1)^2) := by
  have h := (isBigO_refl (fun x : ℂ => (x-1)^2) (𝓝 1)).mul
    ((centeredQuotient_continuous y hy).tendsto.isBigO_one ℂ)
  refine h.congr' ?_ ?_
  · filter_upwards [shifted_nonzero_eventually y hy] with x hx
    symm
    rw [centered_factor x y hx.1 (sub_ne_zero.mpr hy) hx.2.1 hx.2.2]
    unfold centeredQuotient
    ring
  · exact Eventually.of_forall (fun x => mul_one _)

/-- First-order local vanishing of the odd combination. -/
theorem odd_bigO (y : ℂ) (hy : y ≠ 1) :
    (fun x : ℂ => phaseWeight (y/x)-phaseWeight (x*y))
      =O[𝓝 1] (fun x => x-1) := by
  have h := (isBigO_refl (fun x : ℂ => x-1) (𝓝 1)).mul
    ((oddQuotient_continuous y hy).tendsto.isBigO_one ℂ)
  refine h.congr' ?_ ?_
  · filter_upwards [shifted_nonzero_eventually y hy] with x hx
    symm
    rw [odd_factor x y hx.1 hx.2.1 hx.2.2]
    unfold oddQuotient
    ring
  · exact Eventually.of_forall (fun x => mul_one _)

end KAM.I.Cubic
