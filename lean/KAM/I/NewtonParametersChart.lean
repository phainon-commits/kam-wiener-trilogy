import KAM.I.NewtonParametersEnd

/-! Holomorphy in the Banach space of Fourier series at a prescribed width. -/
noncomputable section
namespace KAM.I.Newton.Parameters
open Strip
open Wiener (L1)

def weighted (r : ℝ) (a : Strip.Seq) : L1 :=
  ∑' i : ℤ, lp.single (E := fun _ : ℤ => ℂ) 1 i ((weight r i : ℂ) * a i)

theorem weighted_eq {r : ℝ} {a : Strip.Seq} (ha : Mem r a) :
    weighted r a = Wiener.pack (weight_pos r) ha := by
  let u := Wiener.pack (weight_pos r) ha
  exact (lp.hasSum_single (p := 1) (by simp) u).tsum_eq

theorem weighted_norm {r : ℝ} {a : Strip.Seq} (ha : Mem r a) : ‖weighted r a‖ = size r a := by
  rw [weighted_eq ha]
  exact Wiener.norm_pack (weight_pos r) (f := a) ha

theorem weighted_line {S : Set ℂ} {f : ℂ → Strip.Seq} {r s B : ℝ} (ho : IsOpen S)
    (hs : 0 < s) (h : Hol S f) (b : Bound S (r+s) B f) :
    DifferentiableOn ℂ (fun z => weighted r (f z)) S := by
  let g (i : ℤ) (z : ℂ) := lp.single (E := fun _ : ℤ => ℂ) 1 i
    ((weight r i : ℂ) * f z i)
  have hd (i : ℤ) : DifferentiableOn ℂ (g i) S :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 1 i).differentiable.comp_differentiableOn
      ((h i).const_mul (weight r i : ℂ))
  apply Complex.differentiableOn_tsum_of_summable_norm ((inverse_weight_sum hs).mul_right B)
    hd ho
  intro i z hz
  unfold g
  rw [lp.norm_single (by simp),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (weight_pos r i)]
  have he : weight (r+s) i = weight s i * weight r i := by
    unfold weight
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← div_eq_inv_mul,le_div_iff₀' (weight_pos _ _),← mul_assoc,← he]
  exact ((b z hz).1.coeff i).trans (b z hz).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {u : E → Strip.Seq} {r s B : ℝ}

def line (y v : E) (z : ℂ) := y + z • v

theorem line_diff (y v : E) : Differentiable ℂ (line y v) := by unfold line; fun_prop

def Lines (S : Set E) (u : E → Strip.Seq) : Prop :=
  ∀ y v : E, Hol (line y v ⁻¹' S) (u ∘ line y v)

def Joint (S : Set E) (u : E → Strip.Seq) : Prop :=
  ∀ k, DifferentiableOn ℂ (fun z => u z k) S

theorem Joint.lines (h : Joint S u) : Lines S u :=
  fun y v k => (h k).comp (line_diff y v).differentiableOn (Set.mapsTo_preimage _ _)

theorem Lines.joint (h : Lines S u) (ho : IsOpen S) (hr : 0 ≤ r)
    (hb : ∀ z ∈ S, Mem r (u z) ∧ size r (u z) ≤ B) : Joint S u := by
  intro k
  apply Parameters.joint (B := B) ho
  · intro y v z hz
    exact (h y v k).differentiableAt
      ((ho.preimage (line_diff y v).continuous).mem_nhds hz)
  · intro y hy
    have he := (hb y hy).1.restrict hr
    simpa [mass] using (he.1.coeff k).trans (he.2.trans (hb y hy).2)

theorem Lines.weighted (h : Lines S u) (ho : IsOpen S) (hs : 0 < s)
    (hb : ∀ z ∈ S, Mem (r+s) (u z) ∧ size (r+s) (u z) ≤ B) :
    DifferentiableOn ℂ (fun z => weighted r (u z)) S := by
  apply Parameters.joint (B := B) ho
  · intro y v z hz
    have op := ho.preimage (line_diff y v).continuous
    exact (weighted_line (r := r) (B := B) op hs (h y v)
      (fun w hw => hb _ hw)).differentiableAt (op.mem_nhds hz)
  · intro y hy
    have he := (hb y hy).1.restrict (le_add_of_nonneg_right hs.le)
    rw [weighted_norm he.1]
    exact he.2.trans (hb y hy).2

end KAM.I.Newton.Parameters
