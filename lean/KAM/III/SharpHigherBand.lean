import KAM.III.SharpHigherSum

/-! The non-leading labels cost at most three before the small normalization error. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {δ : ℝ} {a : ℤ → ℕ} {l : ℤ → ℤ} {s : Finset ℤ}

theorem higher_inj (h : ∀ i ∈ s, Label ω P Q L δ F i (a i) (l i))
    (ha : ∀ i ∈ s, 2 ≤ a i) : Set.InjOn (fun i => (a i-2,l i)) s := by
  intro i hi k hk hh
  have hm : a i-2 = a k-2 := congrArg Prod.fst hh
  have hn : l i = l k := congrArg Prod.snd hh
  have hv : a i = a k := by have := ha i hi; have := ha k hk; omega
  exact (h i hi).eq.trans (by rw [hv,hn];exact (h k hk).eq.symm)

theorem higher_band (hd : 0 < δ) (hF : Energy F)
    (h : ∀ i ∈ s, Label ω P Q L δ F i (a i) (l i))
    (ha : ∀ i ∈ s, 2 ≤ a i) :
    ∑ i ∈ s, ticket ω L F i ≤ (Q:ℝ)^(2-r)*(1+2000*δ)*3 := by
  have hu := rest_image s _ (higher_inj h ha)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hh := ha i hi
  have he : ((a i-2:ℕ):ℝ)+2 = (a i:ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hh
  dsimp only
  rw [he,Nat.sub_add_cancel hh]
  exact (h i hi).bill.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (mul_nonneg (by positivity) (inv_nonneg.mpr (sq_nonneg _)))
      (hF.row i)) (by positivity))

theorem single_eq (h : ∀ i ∈ s, Label ω P Q L δ F i (a i) (l i))
    (ha : ∀ i ∈ s, a i = 1) (i : ℤ) (hi : i ∈ s) :
    i = (Q:ℤ)+l i*(P:ℤ) := by
  simpa only [ha i hi,Nat.cast_one,one_mul] using (h i hi).eq

theorem first_band (hd : 0 < δ)
    (h : ∀ i ∈ s, Label ω P Q L δ F i (a i) (l i))
    (ha : ∀ i ∈ s, a i = 1)
    (hg : ∀ b : Finset ℤ, ∑ k ∈ b, w k*‖F ((Q:ℤ)+k*(P:ℤ))‖ ≤ A) :
    ∑ i ∈ s, ticket ω L F i ≤ (Q:ℝ)^(2-r)*(1+2000*δ)*A := by
  have ht : Set.InjOn l s := by
    intro i hi k hk hh
    exact (single_eq h ha _ hi).trans (by rw [hh];exact (single_eq h ha _ hk).symm)
  have hb := hg (s.image l)
  rw [Finset.sum_image ht] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← single_eq h ha i hi]
  simpa only [ha i hi,higherWeight,w,Nat.cast_one,one_mul,Real.one_rpow] using (h i hi).bill

end KAM.III.Sharp
