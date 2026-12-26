import KAM.I.JetSlope

/-! Tracking the two top frequencies simultaneously. The second frequency
is displaced by a fixed integer r, independently of the order. -/
namespace KAM.I.Jet
open Strip

def Front (r : ℤ) (F : Family) (m : ℤ) (Z : ℂ) (x y : ℝ) : Prop :=
  ∃ d, Slope F d ∧ Top (F 0) m Z x ∧ Top d (m+r) Z y

namespace Front
variable {F G : Family} {m n r : ℤ} {Z W : ℂ} {x y u v : ℝ}

theorem weaken (h : Front r F m Z x y) (hu : u ≤ x) (hv : v ≤ y) : Front r F m Z u v := by
  obtain ⟨d,hd,a,b⟩ := h
  exact ⟨d,hd,a.weaken hu,b.weaken hv⟩

theorem zero (r m : ℤ) (Z : ℂ) : Front r 0 m Z 0 0 :=
  ⟨0,Slope.zero,Top.zero _ _,Top.zero _ _⟩

theorem add (h : Front r F m Z x y) (g : Front r G m Z u v) :
    Front r (F+G) m Z (x+u) (y+v) := by
  obtain ⟨d,hd,a,b⟩ := h
  obtain ⟨e,he,c,f⟩ := g
  exact ⟨d+e,hd.add he,a.add c,b.add f⟩

theorem product (h : Front r F m Z x y) (g : Front r G n W u v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Front r (fun t => conv (F t) (G t)) (m+n) (Z*W) (x*u) (y*u+x*v) := by
  obtain ⟨d,hd,a,b⟩ := h
  obtain ⟨e,he,c,f⟩ := g
  refine ⟨_,hd.product he,a.product c hx hu,?_⟩
  have h1 := b.product c hy hu
  have h2 := a.product f hx hv
  rw [show m+r+n = m+n+r by omega] at h1
  rw [← add_assoc] at h2
  exact h1.add h2

theorem scale (h : Front r F m Z x y) (W : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    Front r (fun t => (W*u) • F t) m (W*Z) (u*x) (u*y) := by
  obtain ⟨d,hd,a,b⟩ := h
  exact ⟨_,hd.scale _,a.scale W hu,b.scale W hu⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Family} {x y : ι → ℝ}
    (h : ∀ i ∈ s, Front r (F i) m Z (x i) (y i)) :
    Front r (fun t => ∑ i ∈ s, F i t) m Z (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero r m Z
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem single {ι : Type*} (s : Finset ι) {F : ι → Family} (i : ι) (hi : i ∈ s)
    (h : Front r (F i) m Z x y)
    (h' : ∀ j ∈ s, j ≠ i → Front r (F j) m Z 0 0) :
    Front r (fun t => ∑ j ∈ s, F j t) m Z x y := by
  classical
  have hp := sum s (F := F) (r := r) (m := m) (Z := Z)
    (x := fun j => if j = i then x else 0) (y := fun j => if j = i then y else 0)
    (by
      intro j hj
      by_cases e : j = i
      · subst j; simpa
      · simpa [e] using h' j hj e)
  simpa [hi] using hp

end Front
end KAM.I.Jet
