import KAM.III.BrightPiece

/-! An exact half-open cover within one Taylor cell. -/
noncomputable section
namespace KAM.III.Bright
open Finset Set MeasureTheory Polynomial

def cellKnots (p : ℝ[X]) (T a b : ℝ) (hab : a ≤ b) : Knots a b where
  points := insert a (insert b ((levelCuts p T).filter (· ∈ Ioo a b)))
  left_mem := mem_insert_self _ _
  right_mem := mem_insert_of_mem (mem_insert_self _ _)
  inside := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨le_rfl,hab⟩
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨hab,le_rfl⟩
    · have hu' := (mem_filter.mp hu).2
      exact ⟨hu'.1.le,hu'.2.le⟩

theorem cellKnots_card (p : ℝ[X]) (T a b : ℝ) (hab : a ≤ b) (hp : p.natDegree ≤ 4) :
    (cellKnots p T a b hab).points.card ≤ 22 := by
  let S := (levelCuts p T).filter (· ∈ Ioo a b)
  have hS := (Finset.card_le_card (filter_subset (· ∈ Ioo a b) (levelCuts p T))).trans (levelCuts_card p T hp)
  change S.card ≤ 20 at hS
  have h₁ := card_insert_le b S
  have h₂ := card_insert_le a (insert b S)
  change (insert a (insert b S)).card ≤ 22
  omega

structure Patch (P : ℝ) (U : ℕ) (T a b : ℝ) (g A : ℝ → ℝ) (V : ℝ) where
  arcs : Finset (Cells.Arc U)
  count : arcs.card ≤ 22
  inside : ∀ I ∈ arcs, a ≤ I.left ∧ I.right ≤ b
  disjoint : ∀ I ∈ arcs, ∀ J ∈ arcs, I ≠ J → Disjoint (arcSet I) (arcSet J)
  covers : ∀ u ∈ Ioc a b, A u ≠ 0 → ∃ I ∈ arcs, u ∈ arcSet I
  collar : ∀ I ∈ arcs, ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
    ∀ u ∈ haloSet P I, T ≤ σ*g u ∧ σ*g u ≤ 10*T
  variation : ∀ I ∈ arcs, (∫ u in I.left..I.right, |deriv A u|) ≤ V

theorem patch_exists {P T a b K E : ℝ} {U : ℕ} {g dg : ℝ → ℝ} (p : ℝ[X])
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Cells.step U) (hT : 0 < T) (hK : 0 ≤ K)
    (hχ : ∀ x, |deriv χ x| ≤ K) (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg)
    (hp : p.natDegree ≤ 4)
    (he : ∀ u ∈ Set.Icc a b, |g u-p.eval u| ≤ T/4)
    (hErr : ∀ u ∈ Set.Icc a b, |dg u-p.derivative.eval u| ≤ E)
    (hE : (b-a)*E ≤ T/4) (hE₀ : 0 ≤ E)
    (hHalo : 0 ≤ arcHalo P U)
    (hclose : ∀ u v, |u-v| ≤ arcHalo P U → |g u-g v| ≤ T/4) :
    Nonempty (Patch P U T a b g (weight g T) (29*K)) := by
  classical
  let F := cellKnots p T a b hab
  let S : Finset F.Right := (F.points.erase a).attach.filter
    (fun r => ∃ x ∈ Ioc (F.left r) r.val, weight g T x ≠ 0)
  let f := F.arc hb ha
  let I := S.image f
  have hS : S.card ≤ F.points.card := by
    refine (Finset.card_le_card (filter_subset _ _)).trans ?_
    have hA : (F.points.erase a).attach.card = (F.points.erase a).card := Finset.card_attach
    exact hA.le.trans (Finset.card_le_card (erase_subset _ _))
  have hscope (r : F.Right) : Icc (F.left r) r.val ⊆ Icc a b :=
    Icc_subset_Icc (F.left_ge r) (F.right_le r)
  have hfree (r : F.Right) (u : ℝ) (hu : u ∈ Ioo (F.left r) r.val) : u ∉ levelCuts p T := by
    intro he
    exact F.no_knot r hu (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨he,⟨(F.left_ge r).trans_lt hu.1,hu.2.trans_le (F.right_le r)⟩⟩)))
  have hband (r : F.Right) (hr : r ∈ S) :
      ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
        (∀ u ∈ Icc (F.left r) r.val, 5*T/4 ≤ σ*g u ∧ σ*g u ≤ 29*T/4) ∧
        ∀ u ∈ Icc (F.left r) r.val, |p.eval u| ≤ 7*T := by
    obtain ⟨x,hx,hx'⟩ := (mem_filter.mp hr).2
    exact retained_band hT (hfree r) (fun u hu => he u (hscope r hu)) ⟨hx.1.le,hx.2⟩ hx'
  refine ⟨⟨I,(card_image_le.trans hS).trans (cellKnots_card p T a b hab hp),?_,?_,?_,?_,?_⟩⟩
  · intro J hJ
    obtain ⟨r,_,rfl⟩ := mem_image.mp hJ
    exact ⟨F.left_ge r,F.right_le r⟩
  · intro J hJ R hR hne
    obtain ⟨r,_,rfl⟩ := mem_image.mp hJ
    obtain ⟨s,_,rfl⟩ := mem_image.mp hR
    exact F.disjoint r s (fun h => hne (congrArg f h))
  · intro u hu hu'
    obtain ⟨r,hr⟩ := F.cover hu
    have hmem : r ∈ S := mem_filter.mpr ⟨mem_attach _ _,⟨u,hr,hu'⟩⟩
    exact ⟨f r,mem_image.mpr ⟨r,hmem,rfl⟩,hr⟩
  · intro J hJ
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hJ
    obtain ⟨σ,hσ,hb,_⟩ := hband r hr
    exact ⟨σ,hσ,signed_band_halo (F.left_spec r).2.le hHalo hT hσ hb hclose⟩
  · intro J hJ
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hJ
    obtain ⟨_,_,_,hband'⟩ := hband r hr
    have hp' (u : ℝ) (hu : u ∈ Ioo (F.left r) r.val) : u ∉ rootCuts p.derivative :=
      fun hh => hfree r u hu (mem_union.mpr (.inr hh))
    have hdE : (r.val-F.left r)*E ≤ T/4 := by
      refine (mul_le_mul_of_nonneg_right ?_ hE₀).trans hE
      linarith [F.left_ge r,F.right_le r]
    exact retained_variation (F.left_spec r).2.le hK hT hχ hg hdg hp' hband'
      (fun u hu => hErr u (hscope r hu)) hdE

end KAM.III.Bright
