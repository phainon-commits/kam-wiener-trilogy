import KAM.III.VariationSampling
import KAM.III.SignedComponent

noncomputable section
namespace KAM.III
open Finset Set
open scoped ENNReal

theorem ordered_evariation_sum (f : ℝ → ℝ) (a b : ℕ → ℝ) (l r : ℝ) (n : ℕ)
    (ha : ∀ i, l ≤ a i) (hb : ∀ i, a i ≤ b i) (hr : ∀ i, b i ≤ r)
    (hs : ∀ i, b i ≤ a (i+1)) :
    ∑ i ∈ range n, eVariationOn f (Icc (a i) (b i)) ≤ eVariationOn f (Icc l r) := by
  have h (k : ℕ) :
      ∑ i ∈ range k, eVariationOn f (Icc (a i) (b i)) ≤ eVariationOn f (Icc l (a k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      refine (add_le_add ih (eVariationOn.mono _ (Icc_subset_Icc le_rfl (hs k)))).trans_eq ?_
      simpa only [univ_inter] using eVariationOn.Icc_add_Icc f (s := univ) (ha k)
        ((hb k).trans (hs k)) (mem_univ (a k))
  exact (h n).trans (eVariationOn.mono _ (Icc_subset_Icc le_rfl ((hb n).trans (hr n))))

theorem ordered_variation_sum (f : ℝ → ℝ) (a b : ℕ → ℝ) {l r A : ℝ} (n : ℕ)
    (ha : ∀ i, l ≤ a i) (hb : ∀ i, a i ≤ b i) (hr : ∀ i, b i ≤ r)
    (hs : ∀ i, b i ≤ a (i+1)) (hA : 0 ≤ A)
    (hvar : ∀ (k : ℕ) (v : ℕ → ℝ), Monotone v → (∀ i, v i ∈ Icc l r) →
      partitionVariation f k v ≤ A) :
    let V := fun i => (eVariationOn f (Icc (a i) (b i))).toReal
    (∑ i ∈ range n, V i) ≤ A ∧
      ∀ i (k : ℕ) (v : ℕ → ℝ), Monotone v → (∀ t, v t ∈ Icc (a i) (b i)) →
        partitionVariation f k v ≤ V i := by
  have h := eVariationOn_le_from_partitions hvar
  have H (i : ℕ) : eVariationOn f (Icc (a i) (b i)) ≤ eVariationOn f (Icc l r) :=
    eVariationOn.mono _ (Icc_subset_Icc (ha i) (hr i))
  have hn (i : ℕ) : eVariationOn f (Icc (a i) (b i)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((H i).trans h)
  refine ⟨?_,?_⟩
  · have ho := (ordered_evariation_sum f a b l r n ha hb hr hs).trans h
    have ho' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ho
    rwa [ENNReal.toReal_sum (fun i _ => hn i),ENNReal.toReal_ofReal hA] at ho'
  · intro i k v hv hs'
    have hv' := eVariationOn.sum_le (f := f) hv hs' (n := k)
    simp only [edist_dist,Real.dist_eq,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at hv'
    have H := ENNReal.toReal_mono (hn i) hv'
    rw [ENNReal.toReal_ofReal (sum_nonneg (fun _ _ => abs_nonneg _))] at H
    exact H

theorem ordered_length_sum (a b : ℕ → ℝ) {l r : ℝ} (n : ℕ)
    (ha : ∀ i, l ≤ a i) (hb : ∀ i, a i ≤ b i) (hr : ∀ i, b i ≤ r)
    (hs : ∀ i, b i ≤ a (i+1)) :
    ∑ i ∈ range n, (b i-a i) ≤ r-l := by
  have h (k : ℕ) : ∑ i ∈ range k, (b i-a i) ≤ a k-l := by
    induction k with
    | zero => simpa only [sum_range_zero] using sub_nonneg.mpr (ha 0)
    | succ k ih =>
      rw [sum_range_succ]
      linarith only [ih,hs k]
  exact (h n).trans (sub_le_sub_right ((hb n).trans (hr n)) l)

theorem signed_sum_component_costs {n : ℕ} {a b : ℕ → ℝ} {l r P m U V W E A B : ℝ}
    {X : ℕ → ℂ} {Av Bv : ℕ → ℝ}
    (ha : ∀ i, l ≤ a i) (hb : ∀ i, a i ≤ b i) (hr : ∀ i, b i ≤ r)
    (hs : ∀ i, b i ≤ a (i+1)) (hP : 1 ≤ P) (hm : 0 ≤ m)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hA : ∑ i ∈ range n, Av i ≤ A) (hB : ∑ i ∈ range n, Bv i ≤ B)
    (hX : ∀ i < n,
      let ε := P^(-m)
      let K := W*(b i-a i)+2
      ‖X i‖/U ≤ (2+Av i+4*K+2*Bv i)/(4*ε*U)+
        E*K*((2+m*Real.log P/Real.log 2)/V+3/(4*ε*U))+
        K*(2*ε/V+1/U)) :
    let ε := P^(-m)
    let K := W*(r-l)+2*(n:ℝ)
    ‖∑ i ∈ range n, X i‖/U ≤ (2*(n:ℝ)+A+4*K+2*B)/(4*ε*U)+
      E*K*((2+m*Real.log P/Real.log 2)/V+3/(4*ε*U))+
      K*(2*ε/V+1/U) := by
  let ε := P^(-m)
  let K := fun i => W*(b i-a i)+2
  let K₁ := W*(r-l)+2*(n:ℝ)
  let M := (2+m*Real.log P/Real.log 2)/V+3/(4*ε*U)
  let Q := 2*ε/V+1/U
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hP) _
  have hM : 0 ≤ M := by
    have := Real.log_nonneg hP
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    dsimp [M]
    positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hlen := ordered_length_sum a b n ha hb hr hs
  have hcard : (∑ i ∈ range n, K i) ≤ K₁ := by
    dsimp [K,K₁]
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_comm (n:ℝ)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hlen hW) _
  have H := div_le_div_of_nonneg_right (norm_sum_le (range n) X) hU.le
  rw [sum_div] at H
  refine H.trans ((sum_le_sum (fun i hi => hX i (mem_range.mp hi))).trans ?_)
  change ∑ i ∈ range n, ((2+Av i+4*K i+2*Bv i)/(4*ε*U)+E*K i*M+K i*Q) ≤
    (2*(n:ℝ)+A+4*K₁+2*B)/(4*ε*U)+E*K₁*M+K₁*Q
  rw [sum_add_distrib,sum_add_distrib,← sum_div,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_comm (n:ℝ),← sum_mul,← mul_sum,← sum_mul]
  exact add_le_add (add_le_add
    (div_le_div_of_nonneg_right
      (add_le_add (add_le_add (add_le_add le_rfl hA) (mul_le_mul_of_nonneg_left hcard (by norm_num)))
        (mul_le_mul_of_nonneg_left hB (by norm_num))) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hE) hM))
    (mul_le_mul_of_nonneg_right hcard hQ)

end KAM.III
