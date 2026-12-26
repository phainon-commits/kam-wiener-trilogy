import KAM.III.SignedGridMean
import KAM.III.SignedSlab

noncomputable section
namespace KAM.III
open Finset KAM.I.Strip

def cutReciprocal (ε : ℝ) (x : ℝ) : ℂ :=
  if ε ≤ err x 1 then waveReciprocal x else 0

def periodReciprocal (ε : ℝ) (m : ℤ) (x : ℝ) : ℂ :=
  if (m:ℝ)+ε ≤ x ∧ x ≤ (m:ℝ)+1-ε then waveReciprocal x else 0

theorem err_of_integer_period {x : ℝ} {m : ℤ} (h₁ : (m:ℝ) ≤ x) (h₂ : x ≤ (m:ℝ)+1) :
    err x 1 = min (x-m) ((m:ℝ)+1-x) := by
  unfold err residue
  rw [Int.cast_one,one_mul]
  have h₀ : |x-(round x:ℤ)| ≤ min (x-m) ((m:ℝ)+1-x) := by
    apply le_min
    · exact (round_le x m).trans_eq (abs_of_nonneg (sub_nonneg.mpr h₁))
    · have H := round_le x (m+1)
      rw [Int.cast_add,Int.cast_one,abs_of_nonpos (sub_nonpos.mpr h₂)] at H
      linarith
  refine le_antisymm h₀ ?_
  rcases le_or_gt (round x) m with H|H
  · have Hr : ((round x:ℤ):ℝ) ≤ m := Int.cast_le.mpr H
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have Hr : (m:ℝ)+1 ≤ (round x:ℤ) := by exact_mod_cast (show m+1 ≤ round x by omega)
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

theorem good_floor_period {ε x : ℝ} (hε : 0 < ε) (m : ℤ) :
    ((m:ℝ)+ε ≤ x ∧ x ≤ (m:ℝ)+1-ε) ↔ (⌊x⌋=m ∧ ε ≤ err x 1) := by
  constructor
  · intro h
    have hl : (m:ℝ) ≤ x := by linarith [h.1]
    have hh : x < (m:ℝ)+1 := by linarith [h.2]
    refine ⟨Int.floor_eq_iff.mpr ⟨hl,hh⟩,?_⟩
    rw [err_of_integer_period hl hh.le]
    exact le_min (by linarith [h.1]) (by linarith [h.2])
  · rintro ⟨h,he⟩
    obtain ⟨hl,hh⟩ := Int.floor_eq_iff.mp h
    rw [err_of_integer_period hl hh.le] at he
    exact ⟨by linarith [he.trans (min_le_left _ _)],by linarith [he.trans (min_le_right _ _)]⟩

theorem cutReciprocal_eq_sum {ε x : ℝ} {M : Finset ℤ} (hε : 0 < ε) (hM : ⌊x⌋ ∈ M) :
    cutReciprocal ε x=∑ m ∈ M, periodReciprocal ε m x := by
  classical
  unfold cutReciprocal periodReciprocal
  simp_rw [good_floor_period hε]
  by_cases h : ε ≤ err x 1
  · simp only [h,and_true,if_true]
    rw [sum_ite_eq,if_pos hM]
  · simp [h]

theorem cutReciprocal_norm {ε x : ℝ} (hε : 0 < ε) :
    ‖cutReciprocal ε x‖ ≤ 1/(4*ε) := by
  by_cases he : ε ≤ err x 1
  · simpa only [cutReciprocal,if_pos he] using waveReciprocal_err x hε he
  · simp only [cutReciprocal,if_neg he,norm_zero]
    positivity

theorem periodReciprocal_variation (g : ℕ → ℝ) (n : ℕ) {ε : ℝ} (m : ℤ) (hε : 0 < ε)
    (hg : MonotoneOn g (Set.Iic n) ∨ AntitoneOn g (Set.Iic n)) :
    (∑ i ∈ range n, ‖periodReciprocal ε m (g (i+1))-periodReciprocal ε m (g i)‖) ≤ 4*(1/(4*ε)) := by
  classical
  let t := (range (n+1)).filter (fun i => (m:ℝ)+ε ≤ g i ∧ g i ≤ (m:ℝ)+1-ε)
  have hmem (i : ℕ) : i ∈ t ↔ i ≤ n ∧ (m:ℝ)+ε ≤ g i ∧ g i ≤ (m:ℝ)+1-ε := by
    simp [t]
  by_cases ht : t.Nonempty
  · let a := t.min' ht
    let b := t.max' ht
    have ha := hmem a |>.1 (t.min'_mem ht)
    have hb := hmem b |>.1 (t.max'_mem ht)
    have hab : a ≤ b := t.min'_le b (t.max'_mem ht)
    have htI (i : ℕ) : i ∈ t ↔ a ≤ i ∧ i ≤ b := by
      constructor
      · intro hi
        exact ⟨t.min'_le i hi,t.le_max' i hi⟩
      · rintro ⟨h₁,h₂⟩
        have hin := h₂.trans hb.1
        have hx : g a ≤ g i ∧ g i ≤ g b ∨ g b ≤ g i ∧ g i ≤ g a := by
          rcases hg with H|H
          · exact Or.inl ⟨H ha.1 hin h₁,H hin hb.1 h₂⟩
          · exact Or.inr ⟨H hin hb.1 h₂,H ha.1 hin h₁⟩
        rcases hx with hx|hx
        · exact (hmem i).2 ⟨hin,ha.2.1.trans hx.1,hx.2.trans hb.2.2⟩
        · exact (hmem i).2 ⟨hin,hb.2.1.trans hx.1,hx.2.trans ha.2.2⟩
    have hshift (i : ℕ) (hi : i ≤ b-a) :=
      (hmem (a+i)).mp ((htI (a+i)).mpr ⟨by omega,by omega⟩)
    have hm : (∀ i < b-a, g (a+i) ≤ g (a+(i+1))) ∨
        (∀ i < b-a, g (a+(i+1)) ≤ g (a+i)) := by
      rcases hg with H|H
      · exact Or.inl fun i hi => H (hshift i hi.le).1 (hshift (i+1) hi).1 (by omega)
      · exact Or.inr fun i hi => H (hshift i hi.le).1 (hshift (i+1) hi).1 (by omega)
    have hV := waveReciprocal_grid_variation (fun i => g (a+i)) (b-a) hε
      (fun i hi => (hshift i hi).2.1) (fun i hi => (hshift i hi).2.2) hm
    let R := fun i => periodReciprocal ε m (g i)
    let v := fun i => ‖R (i+1)-R i‖
    have hR (i : ℕ) (hi : i ≤ n) : R i = if i ∈ t then waveReciprocal (g i) else 0 := by
      simp [R,periodReciprocal,hmem,hi]
    have hB (i : ℕ) (hi : i ∈ t) : ‖waveReciprocal (g i)‖ ≤ 1/(4*ε) :=
      (waveReciprocal_nonzeroBound hε ((hmem i).mp hi).2.1 ((hmem i).mp hi).2.2).2
    have hnon : 0 ≤ 1/(4*ε) := by positivity
    have hterm (i : ℕ) (hi : i < n) :
        v i ≤ (if a ≤ i ∧ i < b then ‖waveReciprocal (g (i+1))-waveReciprocal (g i)‖ else 0)
          +(if i+1=a then 1/(4*ε) else 0)+(if i=b then 1/(4*ε) else 0) := by
      dsimp [v]
      rw [hR i hi.le,hR (i+1) hi]
      by_cases h₁ : i ∈ t <;> by_cases h₂ : i+1 ∈ t
      · have ha₁ := (htI i).mp h₁
        have ha₂ := (htI (i+1)).mp h₂
        rw [if_pos h₁,if_pos h₂,if_pos ⟨ha₁.1,by omega⟩]
        simp only [if_neg (show i+1 ≠ a by omega),if_neg (show i ≠ b by omega),add_zero,le_rfl]
      · have ha₁ := (htI i).mp h₁
        have ha₂ := mt (htI (i+1)).mpr h₂
        have he : i=b := by omega
        rw [if_pos h₁,if_neg h₂,if_neg (show ¬(a ≤ i ∧ i < b) by omega),
          if_neg (show i+1 ≠ a by omega),if_pos he,zero_sub,norm_neg,zero_add,zero_add]
        exact hB i h₁
      · have ha₁ := mt (htI i).mpr h₁
        have ha₂ := (htI (i+1)).mp h₂
        have he : i+1=a := by omega
        rw [if_neg h₁,if_pos h₂,if_neg (show ¬(a ≤ i ∧ i < b) by omega),
          if_neg (show i ≠ b by omega),if_pos he,sub_zero,zero_add,add_zero]
        exact hB (i+1) h₂
      · simp only [if_neg h₁,if_neg h₂,sub_self,norm_zero]
        exact add_nonneg (add_nonneg (ite_nonneg (norm_nonneg _) le_rfl) (ite_nonneg hnon le_rfl))
          (ite_nonneg hnon le_rfl)
    have hsum : (∑ i ∈ range n,
        if a ≤ i ∧ i < b then ‖waveReciprocal (g (i+1))-waveReciprocal (g i)‖ else 0) =
        ∑ i ∈ range (b-a), ‖waveReciprocal (g (a+(i+1)))-waveReciprocal (g (a+i))‖ := by
      rw [← sum_filter]
      symm
      refine sum_bij (fun i _ => a+i) (fun i hi => mem_filter.mpr
        ⟨mem_range.mpr (by have := mem_range.mp hi; omega),by have := mem_range.mp hi; omega⟩)
        (fun i _ j _ he => by omega) (fun j hj => ?_) (fun i _ => ?_)
      · have hj' := (mem_filter.mp hj).2
        exact ⟨j-a,mem_range.mpr (by omega),by omega⟩
      · simp [Nat.add_assoc]
    have hleft : (∑ i ∈ range n, if i+1=a then 1/(4*ε) else 0) ≤ 1/(4*ε) := by
      by_cases ha₀ : a=0
      · simpa [ha₀] using hε.le
      have he (i : ℕ) : i+1=a ↔ i=a-1 := by omega
      simp_rw [he]
      rw [sum_ite_eq']
      split <;> first | exact le_rfl | exact hnon
    have hright : (∑ i ∈ range n, if i=b then 1/(4*ε) else 0) ≤ 1/(4*ε) := by
      rw [sum_ite_eq']
      split <;> first | exact le_rfl | exact hnon
    refine (sum_le_sum (fun i hi => hterm i (mem_range.mp hi))).trans ?_
    rw [sum_add_distrib,sum_add_distrib,hsum]
    exact (add_le_add (add_le_add hV hleft) hright).trans_eq (by ring)
  · have hzero (i : ℕ) (hi : i ≤ n) : periodReciprocal ε m (g i)=0 := by
      unfold periodReciprocal
      refine if_neg (fun H => ht ⟨i, (hmem i).2 ⟨hi,H⟩⟩)
    have hsum : (∑ i ∈ range n, ‖periodReciprocal ε m (g (i+1))-periodReciprocal ε m (g i)‖)=0 := by
      apply sum_eq_zero
      intro i hi
      rw [hzero (i+1) (mem_range.mp hi),hzero i (mem_range.mp hi).le,sub_self,norm_zero]
    rw [hsum]
    positivity

theorem floor_image_count {ι : Type*} (g : ι → ℝ) (s : Finset ι) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ i ∈ s, ∀ j ∈ s, |g i-g j| ≤ D) :
    ((s.image fun i => ⌊g i⌋).card:ℝ) ≤ D+2 := by
  refine (integer_grid_card (show 0 ≤ D+1 by linarith) (fun i hi j hj => ?_)).trans_eq (by ring)
  obtain ⟨i',hi',hie⟩ := mem_image.mp hi
  obtain ⟨j',hj',hje⟩ := mem_image.mp hj
  subst i
  subst j
  have h₁ := Int.floor_le (g i')
  have h₂ := Int.lt_floor_add_one (g i')
  have h₃ := Int.floor_le (g j')
  have h₄ := Int.lt_floor_add_one (g j')
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h i' hi' j' hj')).1],
    by linarith [(abs_le.mp (h i' hi' j' hj')).2]⟩

theorem cutReciprocal_grid_variation (g : ℕ → ℝ) (n : ℕ) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 ≤ D) (hd : ∀ i ≤ n, ∀ j ≤ n, |g i-g j| ≤ D)
    (hg : MonotoneOn g (Set.Iic n) ∨ AntitoneOn g (Set.Iic n)) :
    (∑ i ∈ range n, ‖cutReciprocal ε (g (i+1))-cutReciprocal ε (g i)‖) ≤
      (D+2)*(4*(1/(4*ε))) := by
  classical
  let M := (range (n+1)).image fun i => ⌊g i⌋
  have hm (i : ℕ) (hi : i ≤ n) : ⌊g i⌋ ∈ M := mem_image.mpr
    ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩
  calc
    _ ≤ ∑ i ∈ range n, ∑ m ∈ M,
        ‖periodReciprocal ε m (g (i+1))-periodReciprocal ε m (g i)‖ := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [cutReciprocal_eq_sum hε (hm (i+1) hi'),cutReciprocal_eq_sum hε (hm i hi'.le),← sum_sub_distrib]
      exact norm_sum_le _ _
    _ = ∑ m ∈ M, ∑ i ∈ range n,
        ‖periodReciprocal ε m (g (i+1))-periodReciprocal ε m (g i)‖ := sum_comm
    _ ≤ ∑ _ ∈ M, 4*(1/(4*ε)) :=
      sum_le_sum (fun m _ => periodReciprocal_variation g n m hε hg)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (floor_image_count g _ hD
        (fun i hi j hj => hd i (Nat.le_of_lt_succ (mem_range.mp hi)) j
          (Nat.le_of_lt_succ (mem_range.mp hj)))) (by positivity)
end KAM.III
