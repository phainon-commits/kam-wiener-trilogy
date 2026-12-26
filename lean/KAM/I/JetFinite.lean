import KAM.I.JetCompose

/-! Finite support is preserved before any inverse divisor is applied. -/
noncomputable section
namespace KAM.I.Jet
open Strip

def FiniteModes (f : Seq) : Prop := ∃ s : Finset ℤ, Supported s f

namespace FiniteModes

variable {f g : Seq}

theorem mem (hf : FiniteModes f) (ρ : ℝ) : Mem ρ f := by
  obtain ⟨s,hs⟩ := hf
  exact hs.mem ρ

theorem zero : FiniteModes 0 := ⟨∅,fun _ _ => rfl⟩

theorem spike_finite (k : ℤ) (z : ℂ) : FiniteModes (spike k z) := by
  refine ⟨{k},?_⟩
  intro i hi
  simp only [spike,if_neg (show i ≠ k by simpa using hi)]

theorem add (hf : FiniteModes f) (hg : FiniteModes g) : FiniteModes (f+g) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨s∪t,?_⟩
  intro i hi
  rw [Finset.mem_union,not_or] at hi
  rw [Pi.add_apply,hs i hi.1,ht i hi.2,zero_add]

theorem mul (hf : FiniteModes f) (hg : FiniteModes g) : FiniteModes (conv f g) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨(s ×ˢ t).image (fun p => p.1+p.2),?_⟩
  intro i hi
  unfold conv
  suffices he : (fun j => f j * g (i-j)) = fun _ : ℤ => (0 : ℂ) by rw [he,tsum_zero]
  funext j
  by_cases hj : j ∈ s
  · have h : i-j ∉ t := by
      intro h
      exact hi (Finset.mem_image.mpr ⟨(j,i-j),Finset.mem_product.mpr ⟨hj,h⟩,by simp⟩)
    rw [ht _ h,mul_zero]
  · rw [hs _ hj,zero_mul]

theorem scale (hf : FiniteModes f) (z : ℂ) : FiniteModes (z • f) := by
  obtain ⟨s,hs⟩ := hf
  exact ⟨s,fun i hi => by rw [Pi.smul_apply,hs i hi,smul_zero]⟩

theorem inverse (hf : FiniteModes f) (m : Seq) : FiniteModes (Coeff.invertOffZero m f) := by
  obtain ⟨s,hs⟩ := hf
  exact ⟨s,fun i hi => Coeff.diagonal_zero _ _ _ (hs i hi)⟩

theorem sum {ι : Type*} (s : Finset ι) (a : ι → Seq) (h : ∀ i, FiniteModes (a i)) :
    FiniteModes (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem exp {a : Coeffs} (ha : ∀ i, FiniteModes (a i)) (d n j : ℕ) :
    FiniteModes (expCoeff a d n j) := by
  induction n generalizing d j with
  | zero => exact zero
  | succ n ih =>
    cases j with
    | zero => exact spike_finite _ _
    | succ j =>
      change FiniteModes (mulCoeff (shift a) (expCoeff a (d+1) n) j)
      unfold mulCoeff
      exact sum _ _ (fun i => (ha (i+1)).mul (ih _ _))

theorem comp {a : Coeffs} (ha : ∀ i, FiniteModes (a i)) (s : Finset ℤ) (f : Seq) (n j : ℕ) :
    FiniteModes (composition s f a n j) := by
  rw [composition,Finset.sum_apply]
  exact sum _ _ (fun k => (spike_finite k (f k)).mul
    (exp (a := mode k • a) (fun i => (ha i).scale _) 0 n j))

end FiniteModes
end KAM.I.Jet
