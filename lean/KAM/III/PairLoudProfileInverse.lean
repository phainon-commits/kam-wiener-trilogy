import KAM.III.PairLoudProfileTrace
import KAM.I.LiftInverse

noncomputable section
namespace KAM.III.History.Loud
open Set Filter
open scoped Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The true inverse displacement exists for each independent profile angle;
its bound and perturbation estimate are unweighted. -/
theorem profile_inverse_exists (ν : E) (v : E → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : Continuous v) (hsize : ∀ x, |v x| ≤ B) :
    ∃ s : E → ℝ, (∀ x, s x = -v (x+s x • ν)) ∧ (∀ x, |s x| ≤ B) := by
  have hex (x : E) : ∃ y : ℝ, y=-v (x+y • ν) := by
    let f (t : ℝ) := t+v (x+t • ν)
    have hf : Continuous f := by unfold f; fun_prop
    have hlo : f (-B) ≤ 0 := by
      unfold f
      linarith only [(abs_le.mp (hsize (x+(-B) • ν))).2]
    have hhi : 0 ≤ f B := by
      unfold f
      linarith only [(abs_le.mp (hsize (x+B • ν))).1]
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc (show -B≤B by linarith only [hB]) hf.continuousOn
      (show (0:ℝ) ∈ Icc (f (-B)) (f B) from ⟨hlo,hhi⟩)
    exact ⟨y,by unfold f at hy; linarith only [hy]⟩
  choose s hs using hex
  refine ⟨s,hs,fun x => ?_⟩
  rw [hs x,abs_neg]
  exact hsize _

theorem profile_inverse_unique (ν : E) (v : E → ℝ)
    (hline : ∀ x : E, ∀ t u : ℝ, |v (x+t • ν)-v (x+u • ν)| ≤ |t-u|/2)
    {x : E} {a b : ℝ} (ha : a = -v (x+a • ν)) (hb : b = -v (x+b • ν)) : a = b := by
  have H := hline x a b
  have he : v (x+a • ν)-v (x+b • ν)=-(a-b) := by linarith only [ha,hb]
  rw [he,abs_neg] at H
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith only [H]) (abs_nonneg _)))

theorem profile_inverse_delta (ν : E) {v w : E → ℝ} {s t : E → ℝ}
    (hs : ∀ x, s x = -v (x+s x • ν)) (ht : ∀ x, t x = -w (x+t x • ν))
    (hline : ∀ x : E, ∀ t u : ℝ, |v (x+t • ν)-v (x+u • ν)| ≤ |t-u|/2)
    (x : E) :
    |s x-t x| ≤ 2*|v (x+t x • ν)-w (x+t x • ν)| := by
  have he : s x-t x=-(v (x+s x • ν)-v (x+t x • ν))-
      (v (x+t x • ν)-w (x+t x • ν)) := by linarith only [hs x,ht x]
  have H := abs_sub (-(v (x+s x • ν)-v (x+t x • ν)))
    (v (x+t x • ν)-w (x+t x • ν))
  rw [abs_neg,← he] at H
  linarith only [H,hline x (s x) (t x)]

theorem profile_inverse_continuous (ν : E) {v : E → ℝ} {s : E → ℝ}
    (hv : Continuous v) (hs : ∀ x, s x = -v (x+s x • ν))
    (hline : ∀ x : E, ∀ t u : ℝ, |v (x+t • ν)-v (x+u • ν)| ≤ |t-u|/2) :
    Continuous s := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [Metric.continuousAt_iff]
  intro ε hε
  let f := fun x : E => v (x+s y • ν)
  have hf : Continuous f := hv.comp (continuous_id.add continuous_const)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=y)) (ε/2) (by positivity)
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have hbound : |f x-f y| < ε/2 := by simpa only [Real.dist_eq] using hδ' hx
  have he : s x-s y = -(v (x+s x • ν)-v (x+s y • ν))-(f x-f y) := by
    unfold f
    linarith only [hs x,hs y]
  have H := abs_sub (-(v (x+s x • ν)-v (x+s y • ν))) (f x-f y)
  rw [abs_neg,← he] at H
  rw [Real.dist_eq]
  linarith only [H,hline x (s x) (s y),hbound]

theorem profile_inverse_periodic (ν η : E) {v s : E → ℝ}
    (hv : ∀ x, v (x+η)=v x) (hs : ∀ x, s x = -v (x+s x • ν))
    (hline : ∀ x : E, ∀ t u : ℝ, |v (x+t • ν)-v (x+u • ν)| ≤ |t-u|/2) :
    ∀ x, s (x+η)=s x := by
  intro x
  refine profile_inverse_unique ν v hline ?_ (hs x)
  calc
    s (x+η) = -v (x+η+s (x+η) • ν) := hs _
    _ = -v (x+s (x+η) • ν) := by rw [add_right_comm x η _,hv]
end

end KAM.III.History.Loud
