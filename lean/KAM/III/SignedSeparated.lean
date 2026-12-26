import KAM.III.SignedOrdered

noncomputable section
namespace KAM.III
open Finset Set
open scoped ENNReal

theorem separated_evariation_sum {ι : Type*} (f : ℝ → ℝ) (s : Finset ι) (a b : ι → ℝ)
    {l r : ℝ} (ha : ∀ i ∈ s, l ≤ a i) (hb : ∀ i ∈ s, a i ≤ b i) (hr : ∀ i ∈ s, b i ≤ r)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i < a j ∨ b j < a i) :
    ∑ i ∈ s, eVariationOn f (Icc (a i) (b i)) ≤ eVariationOn f (Icc l r) := by
  classical
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let e := (s.image a).max' (he.image _)
      have he' : e ∈ s.image a := (s.image a).max'_mem (he.image _)
      obtain ⟨i,hi,heq⟩ := mem_image.mp he'
      let t := s.erase i
      have ht : t ⊂ s := erase_ssubset hi
      have hsub : t ⊆ s := erase_subset i s
      have hright (j : ι) (hj : j ∈ t) : b j ≤ a i := by
        have hj' := (mem_erase.mp hj).1
        obtain H|H := hs j (hsub hj) i hi hj'
        · exact H.le
        · have ha' : a j ≤ e := (s.image a).le_max' _ (mem_image.mpr ⟨j,hsub hj,rfl⟩)
          rw [← heq] at ha'
          linarith only [H,ha',hb i hi]
      have H := ih t ht (fun j hj => ha j (hsub hj)) (fun j hj => hb j (hsub hj))
        hright (fun j hj k hk hne => hs j (hsub hj) k (hsub hk) hne)
      have hsum := sum_erase_add _ (fun j => eVariationOn f (Icc (a j) (b j))) hi
      change (∑ j ∈ t, eVariationOn f (Icc (a j) (b j)))+
        eVariationOn f (Icc (a i) (b i)) = _ at hsum
      rw [← hsum]
      refine (add_le_add_left H _).trans ?_
      have heq' : eVariationOn f (Icc l (a i))+eVariationOn f (Icc (a i) (b i))=
          eVariationOn f (Icc l (b i)) := by
        simpa only [univ_inter] using eVariationOn.Icc_add_Icc f (s := Set.univ)
          (ha i hi) (hb i hi) (mem_univ (a i))
      exact heq'.trans_le (eVariationOn.mono _ (Icc_subset_Icc le_rfl (hr i hi)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,sum_empty]
      exact zero_le

theorem separated_variation_sum {ι : Type*} (f : ℝ → ℝ) (s : Finset ι) (a b : ι → ℝ)
    {l r A : ℝ} (ha : ∀ i ∈ s, l ≤ a i) (hb : ∀ i ∈ s, a i ≤ b i) (hr : ∀ i ∈ s, b i ≤ r)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i < a j ∨ b j < a i)
    (hA : 0 ≤ A)
    (hvar : ∀ (k : ℕ) (v : ℕ → ℝ), Monotone v → (∀ i, v i ∈ Icc l r) →
      partitionVariation f k v ≤ A) :
    let V := fun i => (eVariationOn f (Icc (a i) (b i))).toReal
    (∑ i ∈ s, V i) ≤ A ∧
      ∀ i ∈ s, ∀ (k : ℕ) (v : ℕ → ℝ), Monotone v → (∀ t, v t ∈ Icc (a i) (b i)) →
        partitionVariation f k v ≤ V i := by
  have h := eVariationOn_le_from_partitions hvar
  have H (i : ι) (hi : i ∈ s) : eVariationOn f (Icc (a i) (b i)) ≤ eVariationOn f (Icc l r) :=
    eVariationOn.mono _ (Icc_subset_Icc (ha i hi) (hr i hi))
  have hn (i : ι) (hi : i ∈ s) : eVariationOn f (Icc (a i) (b i)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((H i hi).trans h)
  refine ⟨?_,?_⟩
  · have ho := (separated_evariation_sum f s a b ha hb hr hs).trans h
    have ho' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ho
    rwa [ENNReal.toReal_sum hn,ENNReal.toReal_ofReal hA] at ho'
  · intro i hi k v hv hs'
    have hv' := eVariationOn.sum_le (f := f) hv hs' (n := k)
    simp only [edist_dist,Real.dist_eq,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at hv'
    have H := ENNReal.toReal_mono (hn i hi) hv'
    rw [ENNReal.toReal_ofReal (sum_nonneg (fun _ _ => abs_nonneg _))] at H
    exact H

theorem separated_length_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {l r : ℝ} (hlr : l ≤ r) (ha : ∀ i ∈ s, l ≤ a i) (hb : ∀ i ∈ s, a i ≤ b i)
    (hr : ∀ i ∈ s, b i ≤ r) (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i < a j ∨ b j < a i) :
    ∑ i ∈ s, (b i-a i) ≤ r-l := by
  have H := separated_evariation_sum id s a b ha hb hr hs
  simp_rw [eVariationOn_id_Icc] at H
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => sub_nonneg.mpr (hb i hi))] at H
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hlr)).mp H

theorem signed_sum_separated_costs {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {l r P m U V W E A B : ℝ}
    {X : ι → ℂ} {Av Bv : ι → ℝ}
    (hlr : l ≤ r) (ha : ∀ i ∈ s, l ≤ a i) (hb : ∀ i ∈ s, a i ≤ b i) (hr : ∀ i ∈ s, b i ≤ r)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i < a j ∨ b j < a i) (hP : 1 ≤ P) (hm : 0 ≤ m)
    (hU : 0 < U) (hV : 0 < V) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hA : ∑ i ∈ s, Av i ≤ A) (hB : ∑ i ∈ s, Bv i ≤ B)
    (hX : ∀ i ∈ s,
      let ε := P^(-m)
      let K := W*(b i-a i)+2
      ‖X i‖/U ≤ (2+Av i+4*K+2*Bv i)/(4*ε*U)+
        E*K*((2+m*Real.log P/Real.log 2)/V+3/(4*ε*U))+
        K*(2*ε/V+1/U)) :
    let ε := P^(-m)
    let K := W*(r-l)+2*(s.card:ℝ)
    ‖∑ i ∈ s, X i‖/U ≤ (2*(s.card:ℝ)+A+4*K+2*B)/(4*ε*U)+
      E*K*((2+m*Real.log P/Real.log 2)/V+3/(4*ε*U))+
      K*(2*ε/V+1/U) := by
  let ε := P^(-m)
  let K := fun i => W*(b i-a i)+2
  let K₁ := W*(r-l)+2*(s.card:ℝ)
  let M := (2+m*Real.log P/Real.log 2)/V+3/(4*ε*U)
  let Q := 2*ε/V+1/U
  have hε : 0 < ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hP) _
  have hM : 0 ≤ M := by
    have := Real.log_nonneg hP
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    dsimp [M]
    positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hlen := separated_length_sum s a b hlr ha hb hr hs
  have hcard : (∑ i ∈ s, K i) ≤ K₁ := by
    dsimp [K,K₁]
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm (s.card:ℝ)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hlen hW) _
  have H := div_le_div_of_nonneg_right (norm_sum_le s X) hU.le
  rw [sum_div] at H
  refine H.trans ((sum_le_sum (fun i hi => hX i hi)).trans ?_)
  change ∑ i ∈ s, ((2+Av i+4*K i+2*Bv i)/(4*ε*U)+E*K i*M+K i*Q) ≤
    (2*(s.card:ℝ)+A+4*K₁+2*B)/(4*ε*U)+E*K₁*M+K₁*Q
  rw [sum_add_distrib,sum_add_distrib,← sum_div,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_comm (s.card:ℝ),← sum_mul,← mul_sum,← sum_mul]
  exact add_le_add (add_le_add
    (div_le_div_of_nonneg_right
      (add_le_add (add_le_add (add_le_add le_rfl hA) (mul_le_mul_of_nonneg_left hcard (by norm_num)))
        (mul_le_mul_of_nonneg_left hB (by norm_num))) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hE) hM))
    (mul_le_mul_of_nonneg_right hcard hQ)

end KAM.III
