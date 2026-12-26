import KAM.III.SignedReciprocal
import KAM.III.SignedDistance

noncomputable section
namespace KAM.III
open Finset KAM.I.Strip

theorem integer_grid_card {s : Finset ℤ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i ∈ s, ∀ j ∈ s, |(i:ℝ)-j| ≤ D) :
    (s.card:ℝ) ≤ D+1 := by
  classical
  by_cases he : s.Nonempty
  · let a := s.min' he
    let b := s.max' he
    have ha : a ∈ s := s.min'_mem he
    have hb : b ∈ s := s.max'_mem he
    have hab : a ≤ b := s.min'_le b hb
    have hsub : s ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨s.min'_le i hi,s.le_max' i hi⟩
    have hc : ((Icc a b).card:ℝ) = (b:ℝ)-a+1 := by
      rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub,Int.cast_add,Int.cast_one]
      ring
    have H := h b hb a ha
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hab))] at H
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hc.trans_le (by linarith))
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    linarith

/-- A strictly monotone proxy sampled at mesh 1/U. The two bounds
are displacement estimates on its real component before cutting. -/
structure GridProxy (g : ℤ → ℝ) (s : Finset ℤ) (U V W : ℝ) : Prop where
  mesh_pos : 0 < U
  speed_pos : 0 < V
  speed_hi : 0 ≤ W
  lower : ∀ i ∈ s, ∀ j ∈ s, V*(|(i:ℝ)-j|/U) ≤ |g i-g j|
  upper : ∀ i ∈ s, ∀ j ∈ s, |g i-g j| ≤ W*(|(i:ℝ)-j|/U)

theorem GridProxy.target_count {g : ℤ → ℝ} {s : Finset ℤ} {U V W : ℝ}
    (a : GridProxy g s U V W) {t : Finset ℤ} (ht : t ⊆ s) {A B : ℝ} (hAB : A ≤ B)
    (h : ∀ i ∈ t, g i ∈ Set.Icc A B) :
    (t.card:ℝ)/U ≤ (B-A)/V+1/U := by
  apply (div_le_iff₀ a.mesh_pos).2
  have hD : 0 ≤ (B-A)*U/V :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hAB) a.mesh_pos.le) a.speed_pos.le
  have hh := integer_grid_card hD (s := t) (fun i hi j hj => ?_)
  · refine hh.trans_eq ?_
    field_simp [a.speed_pos.ne',a.mesh_pos.ne']
  have h₁ := a.lower i (ht hi) j (ht hj)
  have h₂ := (abs_le.mpr ⟨by linarith [(h i hi).1,(h j hj).2],by linarith [(h i hi).2,(h j hj).1]⟩ :
    |g i-g j| ≤ B-A)
  apply (le_div_iff₀ a.speed_pos).2
  have H := mul_le_mul_of_nonneg_right (h₁.trans h₂) a.mesh_pos.le
  rwa [mul_assoc,div_mul_cancel₀ _ a.mesh_pos.ne',mul_comm V] at H

theorem GridProxy.round_count {g : ℤ → ℝ} {s : Finset ℤ} {U V W D : ℝ}
    (a : GridProxy g s U V W) (hD : 0 ≤ D)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, |(i:ℝ)-j| ≤ U*D) :
    ((s.image fun i => round (g i)).card:ℝ) ≤ W*D+2 := by
  classical
  have hWD : 0 ≤ W*D+1 := by linarith [mul_nonneg a.speed_hi hD]
  refine (integer_grid_card hWD (fun m hm n hn => ?_)).trans_eq (by ring)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  have hi' := abs_sub_round (g i)
  have hj' := abs_sub_round (g j)
  have hG := (a.upper i hi j hj).trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ a.mesh_pos).2 ((hdiam i hi j hj).trans_eq (mul_comm U D))) a.speed_hi)
  have H := abs_add_le ((round (g i):ℤ)-g i : ℝ) (g i-g j)
  have H' := abs_add_le (((round (g i):ℤ)-g i : ℝ)+(g i-g j)) (g j-round (g j))
  rw [show ((round (g i):ℤ)-g i : ℝ)+(g i-g j)+(g j-round (g j))=
    ((round (g i):ℤ):ℝ)-round (g j) by ring] at H'
  rw [abs_sub_comm ((round (g i):ℤ):ℝ) (g i)] at H
  linarith

theorem GridProxy.near_count {g : ℤ → ℝ} {s : Finset ℤ} {U V W D ρ : ℝ}
    (a : GridProxy g s U V W) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, |(i:ℝ)-j| ≤ U*D) :
    (((s.filter fun i => |g i-round (g i)| ≤ ρ).card:ℝ)/U) ≤
      (W*D+2)*(2*ρ/V+1/U) := by
  classical
  let t := s.filter fun i => |g i-round (g i)| ≤ ρ
  let M := s.image fun i => round (g i)
  let f := fun m : ℤ => t.filter fun i => round (g i)=m
  have hcover : t ⊆ M.biUnion f := by
    intro i hi
    have hi' := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨round (g i),mem_image.mpr ⟨i,hi'.1,rfl⟩,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hc : t.card ≤ ∑ m ∈ M, (f m).card :=
    (card_le_card hcover).trans (card_biUnion_le)
  have hf (m : ℤ) : ((f m).card:ℝ)/U ≤ 2*ρ/V+1/U := by
    have H := a.target_count (t := f m) (by
      intro i hi
      exact (mem_filter.mp (mem_filter.mp hi).1).1) (A := (m:ℝ)-ρ) (B := (m:ℝ)+ρ)
      (by linarith) (by
        intro i hi
        have hi' := mem_filter.mp hi
        have H := (mem_filter.mp hi'.1).2
        rw [hi'.2] at H
        exact ⟨by linarith [(abs_le.mp H).1],by linarith [(abs_le.mp H).2]⟩)
    exact H.trans_eq (by ring)
  calc
    _ ≤ (∑ m ∈ M, ((f m).card:ℝ))/U := by
      apply div_le_div_of_nonneg_right _ a.mesh_pos.le
      exact_mod_cast hc
    _ ≤ ∑ _ ∈ M, (2*ρ/V+1/U) := by
      simp only [sum_div]
      exact sum_le_sum fun m _ => hf m
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (a.round_count hD hdiam)
        (add_nonneg (div_nonneg (mul_nonneg (by norm_num) hρ) a.speed_pos.le)
          (one_div_nonneg.mpr a.mesh_pos.le))

end KAM.III
