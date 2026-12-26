import KAM.III.CellTrace

/-! Half-open subdivision at a finite ordered set of endpoints. -/
noncomputable section
namespace KAM.III.Bright
open Set Finset

structure Knots (a b : ℝ) where
  points : Finset ℝ
  left_mem : a ∈ points
  right_mem : b ∈ points
  inside : ∀ x ∈ points, x ∈ Set.Icc a b

namespace Knots
variable {a b : ℝ} (F : Knots a b)

def Right := {r : ℝ // r ∈ F.points.erase a}

def predSet (r : F.Right) : Finset ℝ := F.points.filter (fun y => y < r.val)

theorem right_gt (r : F.Right) : a < r.val :=
  lt_of_le_of_ne (F.inside _ (mem_of_mem_erase r.property)).1 (mem_erase.mp r.property).1.symm

theorem predSet_nonempty (r : F.Right) : (F.predSet r).Nonempty :=
  ⟨a,mem_filter.mpr ⟨F.left_mem,F.right_gt r⟩⟩

def left (r : F.Right) : ℝ := (F.predSet r).max' (F.predSet_nonempty r)

theorem left_spec (r : F.Right) : F.left r ∈ F.points ∧ F.left r < r.val :=
  mem_filter.mp (max'_mem (F.predSet r) (F.predSet_nonempty r))

theorem left_ge (r : F.Right) : a ≤ F.left r := (F.inside _ (F.left_spec r).1).1

theorem right_le (r : F.Right) : r.val ≤ b := (F.inside _ (mem_of_mem_erase r.property)).2

theorem no_knot (r : F.Right) {x : ℝ} (hx : x ∈ Set.Ioo (F.left r) r.val) : x ∉ F.points := by
  intro h
  exact (not_lt_of_ge (le_max' (F.predSet r) x (mem_filter.mpr ⟨h,hx.2⟩))) hx.1

theorem ordered (r s : F.Right) (hrs : r.val < s.val) : r.val ≤ F.left s :=
  le_max' (F.predSet s) r.val (mem_filter.mpr ⟨mem_of_mem_erase r.property,hrs⟩)

theorem disjoint (r s : F.Right) (hrs : r ≠ s) :
    Disjoint (Set.Ioc (F.left r) r.val) (Set.Ioc (F.left s) s.val) := by
  apply Set.disjoint_left.mpr
  intro x hxr hxs
  rcases lt_or_gt_of_ne (show r.val ≠ s.val from fun he => hrs (Subtype.ext he)) with h|h
  · exact (not_lt_of_ge (hxr.2.trans (F.ordered r s h))) hxs.1
  · exact (not_lt_of_ge (hxs.2.trans (F.ordered s r h))) hxr.1

theorem cover {x : ℝ} (hx : x ∈ Set.Ioc a b) :
    ∃ r : F.Right, x ∈ Set.Ioc (F.left r) r.val := by
  let S := F.points.filter (fun q => x ≤ q)
  have hS : S.Nonempty := ⟨b,mem_filter.mpr ⟨F.right_mem,hx.2⟩⟩
  let r₀ := S.min' hS
  have hr₀ : r₀ ∈ F.points ∧ x ≤ r₀ := mem_filter.mp (min'_mem S hS)
  have hne : r₀ ≠ a := ne_of_gt (hx.1.trans_le hr₀.2)
  let r : F.Right := ⟨r₀,mem_erase.mpr ⟨hne,hr₀.1⟩⟩
  refine ⟨r,?_,hr₀.2⟩
  by_contra! h
  have hmem : F.left r ∈ S := mem_filter.mpr ⟨(F.left_spec r).1,h⟩
  exact (not_lt_of_ge (min'_le S _ hmem)) (F.left_spec r).2

def arc {U : ℕ} (hr : b ≤ Cells.step U) (ha : 0 ≤ a) (r : F.Right) : Cells.Arc U :=
  ⟨F.left r,r.val,ha.trans (F.left_ge r),(F.left_spec r).2.le,(F.right_le r).trans hr⟩

end Knots
end KAM.III.Bright
