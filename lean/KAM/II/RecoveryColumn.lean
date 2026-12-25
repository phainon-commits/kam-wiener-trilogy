import KAM.II.Recovery
import Mathlib.Analysis.Calculus.MeanValue

/-! Real columns, two signs and the leading minimax obstruction. -/
namespace KAM.II.Recovery
noncomputable section
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

def observed (π : X → X) (ok : X → Prop) (t : ℝ) (g : X) : Prop :=
  ‖g‖ ≤ t ∧ ok g ∧ π g = g

def score (v : X → I → Y) (t : ℝ) (g : X) (i : I) :=
  (1-‖g‖/t)*‖v g i‖

def scores (v : X → I → Y) (π : X → X) (ok : X → Prop) (t : ℝ) : Set ℝ :=
  {z | ∃ g i, observed π ok t g ∧ z = score v t g i}

def Lambda (v : X → I → Y) (π : X → X) (ok : X → Prop) (t : ℝ) :=
  sSup (scores v π ok t)

theorem score_scale {t : ℝ} (ht : 0 < t) (v : X → I → Y) (g : X) (i : I) :
    t*score v t g i = (t-‖g‖)*‖v g i‖ := by
  unfold score
  field_simp

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

theorem signed_estimate {f d : ℝ → Y} {b E r : ℝ} (v : Y)
    (hb : 0 ≤ b)
    (hd : ∀ z ∈ Set.Icc (-b) b, HasDerivWithinAt f (d z) (Set.Icc (-b) b) z)
    (hE : ∀ z ∈ Set.Icc (-b) b, ‖d z - v‖ ≤ E)
    (he : ‖f b - f (-b)‖ ≤ 2*r) :
    b*‖v‖ ≤ r+b*E := by
  have hder : ∀ z ∈ Set.Icc (-b) b, HasDerivWithinAt (fun y => f y - y • v)
      (d z-v) (Set.Icc (-b) b) z := by
    intro z hz
    have hl : HasDerivAt (fun y : ℝ => y • v) v z := by
      simpa only [one_smul] using (hasDerivAt_id' z).smul_const v
    exact (hd z hz).sub hl.hasDerivWithinAt
  have hle : -b ≤ b := by linarith
  have hm := (convex_Icc (-b) b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hE
    (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
  rw [sub_sub_sub_comm, ← sub_smul, show b - -b = 2*b by ring,
    Real.norm_of_nonneg (by positivity), norm_sub_rev] at hm
  have hn := (norm_le_norm_sub_add ((2*b) • v) (f b - f (-b))).trans (add_le_add hm he)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hn
  linarith

variable {π : X →L[ℝ] X} {ok : X → Prop} {t E r : ℝ} {g H : X} {u : X → Y}

omit [NormedSpace ℝ Y] in
theorem hidden_feasible (hg : observed π ok t g) (hH : ‖H‖ ≤ 1) (hz : π H = 0)
    {z : ℝ} (h : |z| ≤ t - ‖g‖) :
    feasible π ok t (g + z • H) ∧ π (g+z • H) = g := by
  have he : π (g+z • H) = g := by rw [map_add,map_smul,hz,smul_zero,add_zero,hg.2.2]
  refine ⟨⟨?_,by rw [he]; exact hg.2.1⟩,he⟩
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  linarith [mul_le_of_le_one_right (abs_nonneg z) hH]

theorem one_column {v : X → I → Y} {i : I}
    (ht : 0 < t) (hg : observed π ok t g) (hH : ‖H‖ ≤ 1) (hz : π H = 0)
    (hE : 0 ≤ E)
    (hd : ∀ z ∈ Set.Icc (-(t-‖g‖)) (t-‖g‖),
      HasDerivWithinAt (fun y : ℝ => u (g + y • H)) (v (g + z • H) i)
        (Set.Icc (-(t-‖g‖)) (t-‖g‖)) z)
    (hc : ∀ z ∈ Set.Icc (-(t-‖g‖)) (t-‖g‖), ‖v (g + z • H) i - v g i‖ ≤ E)
    {A : X → Y} (ha : ∀ f, feasible π ok t f → ‖u f - A (π f)‖ ≤ r) :
    t*score v t g i ≤ r+t*E := by
  let b := t-‖g‖
  have hb : 0 ≤ b := sub_nonneg.mpr hg.1
  obtain ⟨hp,hp'⟩ := hidden_feasible hg hH hz (z := b) (abs_of_nonneg hb).le
  obtain ⟨hm,hm'⟩ := hidden_feasible hg hH hz (z := -b) (by rw [abs_neg,abs_of_nonneg hb])
  rw [score_scale ht]
  have he := pair_le hp hm (hp'.trans hm'.symm) ha
  exact (signed_estimate (v g i) hb hd hc he).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_self _ (norm_nonneg g)) hE))

end
end KAM.II.Recovery
