import KAM.I.JetEdge
import KAM.I.FitCauchy

/-! First-order calculus in an independent amplitude. Supports are uniform
in that amplitude, so finite convolution differentiates termwise. -/
noncomputable section
namespace KAM.I.Jet
open Strip

structure Slope (F : Family) (d : Seq) : Prop where
  finite : ∃ s : Finset ℤ, (∀ t, Supported s (F t)) ∧ Supported s d
  deriv : ∀ i, HasDerivAt (fun t => F t i) (d i) 0

namespace Slope
variable {F G : Family} {a b : Seq}

theorem const {f : Seq} (h : FiniteModes f) : Slope (fun _ => f) 0 := by
  obtain ⟨s,hs⟩ := h
  exact ⟨⟨s,fun _ => hs,fun _ _ => rfl⟩,fun i => hasDerivAt_const _ _⟩

theorem zero : Slope 0 0 := const FiniteModes.zero

theorem add (h : Slope F a) (g : Slope G b) : Slope (F+G) (a+b) := by
  obtain ⟨s,hF,ha⟩ := h.finite
  obtain ⟨t,hG,hb⟩ := g.finite
  refine ⟨⟨s∪t,?_,?_⟩,fun i => (h.deriv i).add (g.deriv i)⟩
  · intro z i hi
    rw [Finset.mem_union,not_or] at hi
    simp [hF z i hi.1,hG z i hi.2]
  · intro i hi
    rw [Finset.mem_union,not_or] at hi
    simp [ha i hi.1,hb i hi.2]

theorem scale (h : Slope F a) (w : ℂ) : Slope (fun t => w • F t) (w • a) := by
  obtain ⟨s,hF,ha⟩ := h.finite
  exact ⟨⟨s,fun t i hi => by simp [hF t i hi],fun i hi => by simp [ha i hi]⟩,
    fun i => (h.deriv i).const_mul w⟩

theorem sum {ι : Type*} (s : Finset ι) (F : ι → Family) (a : ι → Seq)
    (h : ∀ i ∈ s, Slope (F i) (a i)) : Slope (∑ i ∈ s, F i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem conv_sum {s : Finset ℤ} (ha : Supported s a) (b : Seq) (k : ℤ) :
    conv a b k = ∑ i ∈ s, a i * b (k-i) := by
  exact tsum_eq_sum (fun i hi => by simp [ha i hi])

theorem product (h : Slope F a) (g : Slope G b) :
    Slope (fun t => conv (F t) (G t)) (conv a (G 0) + conv (F 0) b) := by
  obtain ⟨s,hF,ha⟩ := h.finite
  obtain ⟨t,hG,hb⟩ := g.finite
  let u := (s ×ˢ t).image (fun p => p.1+p.2)
  have hs {f q : Seq} (hf : Supported s f) (hq : Supported t q) :
      Supported u (conv f q) := by
    intro i hi
    rw [conv_sum hf]
    apply Finset.sum_eq_zero
    intro j hj
    have h' : i-j ∉ t := fun he => hi (Finset.mem_image.mpr
      ⟨(j,i-j),Finset.mem_product.mpr ⟨hj,he⟩,by simp⟩)
    rw [hq _ h',mul_zero]
  refine ⟨⟨u,fun z => hs (hF z) (hG z),?_⟩,?_⟩
  · intro i hi
    rw [Pi.add_apply,hs ha (hG 0) i hi,hs (hF 0) hb i hi,zero_add]
  · intro k
    simp only [Pi.add_apply,conv_sum ha,conv_sum (hF _),← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (fun i _ => (h.deriv i).mul (g.deriv (k-i)))

end Slope
end KAM.I.Jet
