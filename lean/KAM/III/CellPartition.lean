import KAM.III.CellCover

/-! Exact recombination of the block masks and the eight classes. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}


theorem cover_eq (hp : 1 ≤ (P:ℝ)) :
    (blocks P U).biUnion (portion P U) = cells U := by
  ext n
  rw [mem_biUnion]
  constructor
  · rintro ⟨b,_,hn⟩
    exact portion_subset P U b hn
  intro hn
  obtain ⟨hn₀,hn₁⟩ := mem_Ico.mp hn
  let b := n.toNat/width P
  have hl := Nat.div_mul_le_self n.toNat (width P)
  have hu := Nat.lt_mul_div_succ n.toNat (width_pos hp)
  rw [Nat.mul_comm] at hu
  have hb := Nat.div_le_div_right (c:=width P) (show n.toNat ≤ U by omega)
  refine ⟨b,mem_range.mpr (Nat.lt_succ_of_le hb),mem_Ico.mpr ?_⟩
  unfold stop b
  omega

theorem partition (hp : 1 ≤ (P:ℝ)) (cls : ℤ → Fin 8) {Z : Type*} [AddCommMonoid Z]
    (f : ℤ → Z) :
    (∑ n ∈ cells U, f n) = ∑ i : Fin 8, ∑ b ∈ blocks P U, ∑ n ∈ mask P U b cls i, f n := by
  have hu : (∑ n ∈ cells U, f n) = ∑ b ∈ blocks P U, ∑ n ∈ portion P U b, f n := by
    rw [← cover_eq hp]
    exact sum_biUnion (fun _ _ _ _ h => portion_disjoint h)
  rw [hu,sum_comm (s:=univ)]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [mask,sum_filter]
  rw [sum_comm]
  simp

theorem mask_expand {b : ℕ} {cls : ℤ → Fin 8} {i : Fin 8}
    (hd : D ≤ width P) (k : ℕ) (hk : k ∈ range D) :
    (mask P U b cls i).map (shiftEmbedding k) ⊆ expanded P U b := by
  intro j hj
  obtain ⟨n,hn,rfl⟩ := mem_map.mp hj
  have hn' := mem_Ico.mp (mem_filter.mp hn).1
  have := mem_range.mp hk
  apply mem_Ico.mpr
  change (stop P U b:ℤ)-width P ≤ n-k ∧ n-k < stop P U (b+1)
  omega

theorem layout_valid {I : ι → Arc U} {cls : ℤ → Fin 8} {i : Fin 8} (s : Scale P U L l w)
    (hD : D ≤ width P) (hT : (T.card:ℝ) ≤ (P:ℝ)^(0.001931:ℝ))
    (hb : ∀ a ∈ T, ∀ b ∈ blocks P U, Span (I a) P l w G (mask P U b cls i)) :
    Valid (layout P U T) (plan P I cls i) P l w G D := by
  have hp := s.toLarge
  constructor
  · rw [layout,card_product,Nat.cast_mul]
    have hf := hp.small.lower (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    exact (mul_le_mul hT (blocks_bound s) (Nat.cast_nonneg _) (Real.rpow_nonneg hp.pos.le _)).trans
      (((hp.power _).mul (hf.mul (hp.power _))).relax (by norm_num [fee])).le
  rintro ⟨a,b⟩ hj
  have hk := mem_product.mp hj
  refine ⟨(filter_subset ..).trans (portion_subset P U b),mask_expand hD,?_,?_,hb a hk.1 b hk.2⟩
  · have hc : ((expanded P U b).card:ℝ) ≤ 2*width P := by exact_mod_cast expanded_card P U b
    exact hc.trans ((hp.two.mul ((hp.power _).lower (Nat.cast_nonneg _) (width_bound hp).1)).relax
      (by norm_num [fee])).le
  have h := (card_le_card (filter_subset (fun n => cls n=i) (portion P U b))).trans (portion_card P U b)
  exact (Nat.cast_le.mpr h).trans ((width_bound hp).1.trans (hp.raise (by norm_num)))

end KAM.III.Cells
