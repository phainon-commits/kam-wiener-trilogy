import KAM.III.SignedTaylorCuts
import KAM.III.SignedGridCount

noncomputable section
namespace KAM.III
open Finset Set Polynomial

def cutGridLabel (C : Finset ℝ) (grid : ℤ → ℝ) (i : ℤ) : ℕ :=
  if grid i ∈ C then C.card+1 else cutRank C (grid i)

def cutGridFiber (C : Finset ℝ) (grid : ℤ → ℝ) (s : Finset ℤ) (k : ℕ) :=
  s.filter fun i => cutGridLabel C grid i=k

theorem cutGridFiber_sum (C : Finset ℝ) (grid : ℤ → ℝ) (s : Finset ℤ) (a : ℤ → ℂ) :
    ∑ i ∈ s, a i = (∑ i ∈ cutGridFiber C grid s (C.card+1), a i)+
      ∑ k ∈ range (C.card+1), ∑ i ∈ cutGridFiber C grid s k, a i := by
  classical
  have H : (∑ k ∈ range (C.card+2), ∑ i ∈ cutGridFiber C grid s k, a i) =
      ∑ i ∈ s, a i := by
    unfold cutGridFiber
    exact sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (by
      unfold cutGridLabel
      split
      · omega
      · have h := cutRank_le C (grid i); omega)) _
  rw [← H,sum_range_succ,add_comm]

theorem cutGridFiber_root_card (C : Finset ℝ) {grid : ℤ → ℝ} (hX : Function.Injective grid)
    (s : Finset ℤ) :
    (cutGridFiber C grid s (C.card+1)).card ≤ C.card := by
  classical
  let t := cutGridFiber C grid s (C.card+1)
  have hsub : t.image grid ⊆ C := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hh := (mem_filter.mp hi).2
    unfold cutGridLabel at hh
    by_contra! H
    rw [if_neg H] at hh
    have H' := cutRank_le C (grid i)
    omega
  rw [← card_image_of_injective _ hX]
  exact card_le_card hsub

theorem cutGridFiber_interval (C : Finset ℝ) {grid : ℤ → ℝ} (hX : Monotone grid)
    {l r : ℤ} (k : ℕ) (hk : k ≤ C.card) {i j : ℤ}
    (hi : i ∈ cutGridFiber C grid (Finset.Icc l r) k)
    (hj : j ∈ cutGridFiber C grid (Finset.Icc l r) k) (hij : i ≤ j) :
    Finset.Icc i j ⊆ cutGridFiber C grid (Finset.Icc l r) k ∧
      grid j ∉ C ∧ cutRank C (grid i)=cutRank C (grid j) := by
  have hi' := mem_filter.mp hi
  have hj' := mem_filter.mp hj
  have hix : grid i ∉ C := by
    intro H
    have he := hi'.2
    rw [cutGridLabel,if_pos H] at he
    omega
  have hjx : grid j ∉ C := by
    intro H
    have he := hj'.2
    rw [cutGridLabel,if_pos H] at he
    omega
  have hki := hi'.2
  have hkj := hj'.2
  rw [cutGridLabel,if_neg hix] at hki
  rw [cutGridLabel,if_neg hjx] at hkj
  have hr := hki.trans hkj.symm
  refine ⟨?_,hjx,hr⟩
  intro t ht
  have ht' := Finset.mem_Icc.mp ht
  have htX : grid t ∈ Set.Icc (grid i) (grid j) := ⟨hX ht'.1,hX ht'.2⟩
  have hXt := cutRank_interval (hX hij) hr hjx (grid t) htX
  refine mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi'.1).1.trans ht'.1,ht'.2.trans (Finset.mem_Icc.mp hj'.1).2⟩,?_⟩
  rw [cutGridLabel,if_neg hXt]
  exact le_antisymm ((cutRank_mono C htX.2).trans_eq hkj)
    (hki.symm.trans_le (cutRank_mono C htX.1))

theorem cutGridFiber_as_interval (C : Finset ℝ) {grid : ℤ → ℝ} (hX : Monotone grid)
    {l r : ℤ} {k : ℕ} (hk : k ≤ C.card)
    (h : (cutGridFiber C grid (Finset.Icc l r) k).Nonempty) :
    let s := cutGridFiber C grid (Finset.Icc l r) k
    let i := s.min' h
    let j := s.max' h
    l ≤ i ∧ i ≤ j ∧ j ≤ r ∧ s=Finset.Icc i j ∧ grid j ∉ C ∧
      cutRank C (grid i)=cutRank C (grid j) := by
  let s := cutGridFiber C grid (Finset.Icc l r) k
  let i := s.min' h
  let j := s.max' h
  have hi : i ∈ s := s.min'_mem h
  have hj : j ∈ s := s.max'_mem h
  have hij : i ≤ j := s.min'_le j hj
  have hs := cutGridFiber_interval C hX k hk hi hj hij
  refine ⟨(Finset.mem_Icc.mp (mem_filter.mp hi).1).1,hij,
    (Finset.mem_Icc.mp (mem_filter.mp hj).1).2,Finset.Subset.antisymm ?_ hs.1,hs.2⟩
  exact fun t ht => Finset.mem_Icc.mpr ⟨s.min'_le t ht,s.le_max' t ht⟩

theorem signedTaylor_grid_sum (p : ℝ[X]) {T D U grid₀ : ℝ} {l r : ℤ} (a : ℤ → ℂ)
    (hT : 0 ≤ T) (hD : 0 < D) (hU : 0 < U) (ha : ∀ i ∈ Finset.Icc l r, ‖a i‖ ≤ 1)
    (hzero : ∀ i ∈ Finset.Icc l r, T ≤ |p.eval ((i:ℝ)/U+grid₀)| → a i=0)
    (cost : ℕ → ℝ) (hC : ∀ k, 0 ≤ cost k)
    (hgood : ∀ (k : ℕ) (i j : ℤ), l ≤ i → i ≤ j → j ≤ r →
      cutGridFiber (signedTaylorCuts p T D) (fun t => (t:ℝ)/U+grid₀) (Finset.Icc l r) k = Finset.Icc i j →
      (∀ x ∈ Set.Icc ((i:ℝ)/U+grid₀) ((j:ℝ)/U+grid₀), |p.eval x| ≤ T ∧ |p.derivative.eval x| ≤ D) →
      ‖∑ t ∈ Finset.Icc i j, a t‖/U ≤ cost k) :
    ‖∑ i ∈ Finset.Icc l r, a i‖/U ≤
      (4*(p.natDegree:ℝ))/U+(4*(p.natDegree:ℝ)+1)*(2*T/D+1/U)+
        ∑ k ∈ range ((signedTaylorCuts p T D).card+1), cost k := by
  classical
  let grid := fun i : ℤ => (i:ℝ)/U+grid₀
  let B := signedTaylorCuts p T D
  let s := Finset.Icc l r
  let f := cutGridFiber B grid s
  have hX : Monotone grid := fun i j h => add_le_add_left
    (div_le_div_of_nonneg_right (Int.cast_le.mpr h) hU.le) _
  have hXin : Function.Injective grid := by
    intro i j h
    dsimp [grid] at h
    have H := (div_left_inj' hU.ne').mp (add_right_cancel h)
    exact_mod_cast H
  have hF (k : ℕ) (hk : k ≤ B.card) :
      ‖∑ i ∈ f k, a i‖/U ≤ 2*T/D+1/U+cost k := by
    by_cases he : (f k).Nonempty
    · obtain ⟨hil,hij,hjr,hef,hjx,hr⟩ := cutGridFiber_as_interval B hX hk he
      let i := (f k).min' he
      let j := (f k).max' he
      change f k=Finset.Icc i j at hef
      change grid j ∉ B at hjx
      change cutRank B (grid i)=cutRank B (grid j) at hr
      have H := signedTaylor_region (p := p) (T := T) (D := D) (hX hij) hD hjx hr
      rcases H with hzero'|⟨hval,hder|hshort⟩
      · have hz : ∑ i ∈ f k, a i=0 := by
          apply sum_eq_zero
          intro t ht
          have ht' := Finset.mem_Icc.mp (hef ▸ ht)
          exact hzero t (Finset.mem_Icc.mpr ⟨hil.trans ht'.1,ht'.2.trans hjr⟩)
            (hzero' (grid t) ⟨hX ht'.1,hX ht'.2⟩)
        rw [hz,norm_zero,zero_div]
        have := hC k
        positivity
      · rw [hef]
        exact (hgood k i j hil hij hjr hef (fun x hx => ⟨hval x hx,hder x hx⟩)).trans
          (le_add_of_nonneg_left (by positivity))
      · have hc : ((f k).card:ℝ)/U ≤ grid j-grid i+1/U := by
          have H := integer_grid_card (s := f k) (D := U*(grid j-grid i)) (mul_nonneg hU.le (sub_nonneg.mpr (hX hij)))
            (fun t ht t' ht' => ?_)
          · apply (div_le_iff₀ hU).2
            exact H.trans_eq (by field_simp [hU.ne'])
          · have h₁ := Finset.mem_Icc.mp (hef ▸ ht)
            have h₂ := Finset.mem_Icc.mp (hef ▸ ht')
            have He : |grid t-grid t'| ≤ grid j-grid i :=
              abs_le.mpr ⟨by linarith [hX h₁.1,hX h₂.2],by linarith [hX h₁.2,hX h₂.1]⟩
            rwa [show grid t-grid t'=((t:ℝ)-t')/U by dsimp [grid]; ring,
              abs_div,abs_of_pos hU,div_le_iff₀ hU,mul_comm] at He
        have hb : ‖∑ i ∈ f k, a i‖ ≤ (f k).card := (norm_sum_le _ _).trans (by
          simpa only [sum_const,nsmul_eq_mul,mul_one] using
            (sum_le_sum (s := f k) (fun i hi => ha i (mem_filter.mp hi).1)))
        refine (div_le_div_of_nonneg_right hb hU.le).trans (hc.trans ?_)
        linarith [hC k]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero,zero_div]
      have := hC k
      positivity
  have hfroot : ‖∑ i ∈ f (B.card+1), a i‖/U ≤ (B.card:ℝ)/U := by
    apply div_le_div_of_nonneg_right _ hU.le
    refine (norm_sum_le _ _).trans ?_
    have H := sum_le_sum (s := f (B.card+1)) (fun i hi => ha i (mem_filter.mp hi).1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at H
    exact H.trans (Nat.cast_le.mpr (cutGridFiber_root_card B hXin s))
  rw [cutGridFiber_sum B grid s a]
  refine ((div_le_div_of_nonneg_right (norm_add_le _ _) hU.le).trans_eq (add_div _ _ _)).trans ?_
  have hsum := (div_le_div_of_nonneg_right (norm_sum_le (range (B.card+1))
    (fun k => ∑ i ∈ f k, a i)) hU.le)
  rw [sum_div] at hsum
  have H := sum_le_sum (s := range (B.card+1))
    (fun k hk => hF k (Nat.le_of_lt_succ (mem_range.mp hk)))
  rw [sum_add_distrib] at H
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at H
  have hdeg : (B.card:ℝ) ≤ 4*(p.natDegree:ℝ) := by exact_mod_cast signedTaylorCuts_card p T D
  have hh := add_le_add (hfroot.trans (div_le_div_of_nonneg_right hdeg hU.le))
    ((hsum.trans H).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (add_le_add_left hdeg _) (by positivity)) _))
  exact hh.trans_eq (by dsimp [B]; ring)
end KAM.III
