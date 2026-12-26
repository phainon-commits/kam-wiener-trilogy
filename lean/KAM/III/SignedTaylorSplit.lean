import KAM.III.SignedTaylorGrid
import KAM.III.SignedSeparated

noncomputable section
namespace KAM.III
open Finset Polynomial Set

structure TaylorGridSplit (s : Finset ℤ) (a : ℤ → ℂ) (grid : ℤ → ℝ)
    (l r F T D : ℝ) (degree : ℕ) (Q Q₁ : ℝ → ℝ) (E₀ E₁ : ℝ) where
  pieces : Finset (ℤ×ℕ)
  lo : ℤ×ℕ → ℤ
  hi : ℤ×ℕ → ℤ
  card_bound : (pieces.card:ℝ) ≤ ((r-l)*F+2)*(4*(degree:ℝ)+1)
  order : ∀ p ∈ pieces, lo p ≤ hi p
  bounds : ∀ p ∈ pieces, l ≤ grid (lo p) ∧ grid (hi p) ≤ r
  separated : ∀ p ∈ pieces, ∀ q ∈ pieces, p ≠ q → hi p < lo q ∨ hi q < lo p
  value : ∀ p ∈ pieces, ∀ x ∈ Set.Icc (grid (lo p)) (grid (hi p)), |Q x| ≤ T+E₀
  derivative : ∀ p ∈ pieces, ∀ x ∈ Set.Icc (grid (lo p)) (grid (hi p)), |Q₁ x| ≤ D+E₁
  discarded : ∀ U > (0:ℝ), (∀ i j, grid i-grid j=((i:ℝ)-j)/U) →
    ‖(∑ i ∈ s, a i)-∑ p ∈ pieces, ∑ i ∈ Finset.Icc (lo p) (hi p), a i‖/U ≤
      ((r-l)*F+2)*(4*(degree:ℝ)/U+(4*(degree:ℝ)+1)*(2*T/D+1/U))

def taylorGridSplit {l r F T D E₀ E₁ : ℝ} {i₀ i₁ : ℤ} (grid : ℤ → ℝ) (a : ℤ → ℂ)
    (Q Q₁ : ℝ → ℝ) (p : ℤ → ℝ[X]) (degree : ℕ)
    (hlr : l ≤ r) (hF : 0 < F) (hT : 0 ≤ T) (hD : 0 < D)
    (hg : StrictMono grid) (hgrid : ∀ i ∈ Finset.Icc i₀ i₁, grid i ∈ Set.Icc l r)
    (hdeg : ∀ k : ℤ, (p k).natDegree ≤ degree)
    (hApprox : ∀ k : ℤ, ∀ x ∈ Set.Icc (l+k/F) (l+(k+1)/F),
      |Q x-(p k).eval x| ≤ E₀ ∧ |Q₁ x-(p k).derivative.eval x| ≤ E₁)
    (hWeight : ∀ i ∈ Finset.Icc i₀ i₁, ‖a i‖ ≤ 1)
    (hZero : ∀ (k i : ℤ), i ∈ Finset.Icc i₀ i₁ →
      grid i ∈ Set.Icc (l+k/F) (l+(k+1)/F) → T ≤ |(p k).eval (grid i)| → a i=0) :
    TaylorGridSplit (Finset.Icc i₀ i₁) a grid l r F T D degree Q Q₁ E₀ E₁ := by
  classical
  let s := Finset.Icc i₀ i₁
  let block (i : ℤ) := ⌊F*(grid i-l)⌋
  let C (k : ℤ) := signedTaylorCuts (p k) T D
  let tag (i : ℤ) := (block i,cutGridLabel (C (block i)) grid i)
  let blocks := s.image block
  let rootSet := s.filter fun i => grid i ∈ C (block i)
  let regular := s.filter fun i => grid i ∉ C (block i)
  let all := regular.image tag
  let fiber (q : ℤ×ℕ) := regular.filter fun i => tag i=q
  have hfiber (q : ℤ×ℕ) (hq : q ∈ all) : (fiber q).Nonempty := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  let lo (q : ℤ×ℕ) := if hq : q ∈ all then (fiber q).min' (hfiber q hq) else 0
  let hi (q : ℤ×ℕ) := if hq : q ∈ all then (fiber q).max' (hfiber q hq) else 0
  have hLo (q : ℤ×ℕ) (hq : q ∈ all) : lo q ∈ fiber q := by
    simp only [lo,dif_pos hq]
    exact (fiber q).min'_mem _
  have hHi (q : ℤ×ℕ) (hq : q ∈ all) : hi q ∈ fiber q := by
    simp only [hi,dif_pos hq]
    exact (fiber q).max'_mem _
  have hBounds (q : ℤ×ℕ) (hq : q ∈ all) : lo q ≤ hi q ∧
      ∀ i ∈ fiber q, lo q ≤ i ∧ i ≤ hi q := by
    have H (i : ℤ) (h : i ∈ fiber q) : lo q ≤ i ∧ i ≤ hi q := by
      simp only [lo,hi,dif_pos hq]
      exact ⟨(fiber q).min'_le i h,(fiber q).le_max' i h⟩
    exact ⟨(H _ (hHi q hq)).1,H⟩
  have hBlock (i : ℤ) : grid i ∈ Set.Icc (l+(block i:ℝ)/F) (l+((block i:ℝ)+1)/F) := by
    have hf := Int.floor_le (F*(grid i-l))
    have hf' := Int.lt_floor_add_one (F*(grid i-l))
    have h₁ : (block i:ℝ)/F ≤ grid i-l := by
      apply (div_le_iff₀ hF).2
      linarith only [show (block i:ℝ) ≤ F*(grid i-l) from hf]
    have h₂ : grid i-l ≤ ((block i:ℝ)+1)/F := by
      apply (le_div_iff₀ hF).2
      linarith only [show F*(grid i-l) < (block i:ℝ)+1 from hf']
    exact ⟨by linarith,by linarith⟩
  have hTag {q : ℤ×ℕ} {i : ℤ} (h : i ∈ fiber q) :
      i ∈ s ∧ block i=q.1 ∧ grid i ∉ C q.1 ∧ cutRank (C q.1) (grid i)=q.2 := by
    have h₁ := mem_filter.mp h
    have h₂ := mem_filter.mp h₁.1
    have h₃ : block i=q.1 := congrArg Prod.fst h₁.2
    have h₄ : cutGridLabel (C (block i)) grid i=q.2 := congrArg Prod.snd h₁.2
    rw [cutGridLabel,if_neg h₂.2,h₃] at h₄
    exact ⟨h₂.1,h₃,by simpa only [← h₃] using h₂.2,h₄⟩
  have hI (q : ℤ×ℕ) (hq : q ∈ all) : fiber q=Finset.Icc (lo q) (hi q) := by
    apply Finset.Subset.antisymm (fun i hi' => Finset.mem_Icc.mpr ((hBounds q hq).2 i hi'))
    intro i hx
    have hx' := Finset.mem_Icc.mp hx
    have hL := hTag (hLo q hq)
    have hR := hTag (hHi q hq)
    have hs' : i ∈ s := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hL.1).1.trans hx'.1,
      hx'.2.trans (Finset.mem_Icc.mp hR.1).2⟩
    have hbm : Monotone block := fun i j h => Int.floor_mono (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hg.monotone h) _) hF.le)
    have heq : block i=q.1 := le_antisymm ((hbm hx'.2).trans_eq hR.2.1)
      (hL.2.1.symm.trans_le (hbm hx'.1))
    have hgp : grid i ∈ Set.Icc (grid (lo q)) (grid (hi q)) :=
      ⟨hg.monotone hx'.1,hg.monotone hx'.2⟩
    have hn := cutRank_interval (hg.monotone (hBounds q hq).1) (hL.2.2.2.trans hR.2.2.2.symm)
      hR.2.2.1 (grid i) hgp
    have hrank : cutRank (C q.1) (grid i)=q.2 := le_antisymm
      (((cutRank_mono _) hgp.2).trans_eq hR.2.2.2)
      (hL.2.2.2.symm.trans_le ((cutRank_mono _) hgp.1))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hs',by rwa [heq]⟩,?_⟩
    unfold tag
    rw [heq,cutGridLabel,if_neg hn,hrank]
  have hqBlock (q : ℤ×ℕ) (hq : q ∈ all) :
      Set.Icc (grid (lo q)) (grid (hi q)) ⊆ Set.Icc (l+(q.1:ℝ)/F) (l+((q.1:ℝ)+1)/F) := by
    have hL := hBlock (lo q)
    have hR := hBlock (hi q)
    rw [(hTag (hLo q hq)).2.1] at hL
    rw [(hTag (hHi q hq)).2.1] at hR
    exact Icc_subset_Icc hL.1 hR.2
  let good (q : ℤ×ℕ) : Prop :=
    ∀ x ∈ Set.Icc (grid (lo q)) (grid (hi q)), |(p q.1).eval x| ≤ T ∧ |(p q.1).derivative.eval x| ≤ D
  let pieces := all.filter good
  have hCard (k : ℤ) : ((C k).card:ℝ) ≤ 4*(degree:ℝ) := by
    exact_mod_cast (signedTaylorCuts_card (p k) T D).trans (Nat.mul_le_mul_left 4 (hdeg k))
  have hCardB : (blocks.card:ℝ) ≤ (r-l)*F+2 := by
    have h := floor_image_count (fun i : ℤ => F*(grid i-l)) s
      (show 0 ≤ (r-l)*F by positivity) (fun i hi j hj => ?_)
    · exact h
    · rw [← mul_sub,abs_mul,abs_of_pos hF]
      have H : |grid i-l-(grid j-l)| ≤ r-l := abs_le.mpr
        ⟨by linarith [(hgrid i hi).1,(hgrid j hj).2],by linarith [(hgrid i hi).2,(hgrid j hj).1]⟩
      exact (mul_le_mul_of_nonneg_left H hF.le).trans_eq (mul_comm _ _)
  have hCardAll : (all.card:ℝ) ≤ ((r-l)*F+2)*(4*(degree:ℝ)+1) := by
    have hsub : all ⊆ blocks ×ˢ range (4*degree+1) := by
      intro q hq
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hq
      have hi'' := mem_filter.mp hi'
      have h := cutRank_le (C (block i)) (grid i)
      have h' : (C (block i)).card ≤ 4*degree := by exact_mod_cast hCard (block i)
      exact mem_product.mpr ⟨mem_image.mpr ⟨i,hi''.1,rfl⟩,
        mem_range.mpr (by unfold tag cutGridLabel; rw [if_neg hi''.2]; omega)⟩
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
    rw [card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hCardB (by positivity)
  have hSep (p q : ℤ×ℕ) (hp : p ∈ all) (hq : q ∈ all) (hne : p ≠ q) :
      hi p < lo q ∨ hi q < lo p := by
    by_contra! H
    have hm : max (lo p) (lo q) ∈ fiber p ∧ max (lo p) (lo q) ∈ fiber q := by
      rw [hI p hp,hI q hq]
      exact ⟨Finset.mem_Icc.mpr ⟨le_max_left _ _,max_le (hBounds p hp).1 H.1⟩,
        Finset.mem_Icc.mpr ⟨le_max_right _ _,max_le H.2 (hBounds q hq).1⟩⟩
    exact hne ((mem_filter.mp hm.1).2.symm.trans (mem_filter.mp hm.2).2)
  refine ⟨pieces,lo,hi,?_ ,?_,?_,?_,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_le_card (filter_subset _ _))).trans hCardAll
  · exact fun p hp => (hBounds p (mem_filter.mp hp).1).1
  · intro p hp
    have H := (mem_filter.mp hp).1
    exact ⟨(hgrid _ (hTag (hLo p H)).1).1,(hgrid _ (hTag (hHi p H)).1).2⟩
  · exact fun p hp q hq hne => hSep p q (mem_filter.mp hp).1 (mem_filter.mp hq).1 hne
  · intro q hq x hx
    have hq' := mem_filter.mp hq
    have H := (hApprox q.1 x (hqBlock q hq'.1 hx)).1
    have H' := (abs_add_le (Q x-(p q.1).eval x) ((p q.1).eval x)).trans
      ((add_le_add H (hq'.2 x hx).1).trans_eq (add_comm E₀ T))
    rwa [sub_add_cancel] at H'
  · intro q hq x hx
    have hq' := mem_filter.mp hq
    have H := (hApprox q.1 x (hqBlock q hq'.1 hx)).2
    have H' := (abs_add_le (Q₁ x-(p q.1).derivative.eval x) ((p q.1).derivative.eval x)).trans
      ((add_le_add H (hq'.2 x hx).2).trans_eq (add_comm E₁ D))
    rwa [sub_add_cancel] at H'
  · intro U hU hU'
    have hRoot : (rootSet.card:ℝ) ≤ ((r-l)*F+2)*(4*(degree:ℝ)) := by
      have hMaps (i : ℤ) (hi : i ∈ rootSet) : block i ∈ blocks :=
        mem_image.mpr ⟨i,(mem_filter.mp hi).1,rfl⟩
      have H : ∀ k ∈ blocks, (((rootSet.filter fun i => block i=k).card):ℝ) ≤ 4*(degree:ℝ) := by
        intro k _
        let ss := rootSet.filter fun i => block i=k
        have he : ss.image grid ⊆ C k := by
          intro x hx
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
          have H := (mem_filter.mp (mem_filter.mp hi).1).2
          rwa [(mem_filter.mp hi).2] at H
        have hcard := Finset.card_le_card he
        rw [Finset.card_image_of_injective _ hg.injective] at hcard
        exact (Nat.cast_le.mpr hcard).trans (hCard k)
      have hsum := sum_fiberwise_of_maps_to hMaps (fun _ => (1:ℝ))
      simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
      rw [← hsum]
      refine (sum_le_sum H).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCardB (by positivity)
    have hBad (q : ℤ×ℕ) (hq : q ∈ all) (hn : ¬ good q) :
        ‖∑ i ∈ fiber q, a i‖/U ≤ 2*T/D+1/U := by
      have hL := hTag (hLo q hq)
      have hR := hTag (hHi q hq)
      have H := signedTaylor_region (p := p q.1) (T := T) (D := D)
        (hg.monotone (hBounds q hq).1) hD hR.2.2.1 (hL.2.2.2.trans hR.2.2.2.symm)
      rcases H with H|⟨hV,hD'|hShort⟩
      · have hz : ∑ i ∈ fiber q, a i=0 := by
          apply sum_eq_zero
          intro i hi'
          have hx := (hBounds q hq).2 i hi'
          have hx' : grid i ∈ Set.Icc (grid (lo q)) (grid (hi q)) :=
            ⟨hg.monotone hx.1,hg.monotone hx.2⟩
          exact hZero q.1 i (hTag hi').1 (hqBlock q hq hx') (H (grid i) hx')
        rw [hz,norm_zero,zero_div]
        positivity
      · exact False.elim (hn (fun x hx => ⟨hV x hx,hD' x hx⟩))
      · have hc : ((fiber q).card:ℝ)/U ≤ grid (hi q)-grid (lo q)+1/U := by
          apply (div_le_iff₀ hU).2
          refine (integer_grid_card (s := fiber q) (D := U*(grid (hi q)-grid (lo q)))
            (mul_nonneg hU.le (sub_nonneg.mpr (hg.monotone (hBounds q hq).1))) ?_).trans_eq ?_
          · intro i hi' j hj'
            have hx := (hBounds q hq).2 i hi'
            have hy := (hBounds q hq).2 j hj'
            have H : |grid i-grid j| ≤ grid (hi q)-grid (lo q) :=
              abs_le.mpr ⟨by linarith [hg.monotone hx.1,hg.monotone hy.2],
                by linarith [hg.monotone hx.2,hg.monotone hy.1]⟩
            rwa [hU',abs_div,abs_of_pos hU,div_le_iff₀ hU,mul_comm] at H
          · field_simp [hU.ne']
        have H := (norm_sum_le (fiber q) a).trans
          (show ∑ i ∈ fiber q, ‖a i‖ ≤ ((fiber q).card:ℝ) from by
            simpa only [sum_const,nsmul_eq_mul,mul_one] using
              (sum_le_sum (s := fiber q) (fun i hi' => hWeight i (hTag hi').1)))
        exact (div_le_div_of_nonneg_right H hU.le).trans (hc.trans (add_le_add_left hShort _))
    have hCReg : ∑ i ∈ regular, a i = ∑ q ∈ all, ∑ i ∈ fiber q, a i :=
      (sum_fiberwise_of_maps_to (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩) a).symm
    have hsplit : (∑ i ∈ s, a i)-∑ p ∈ pieces, ∑ i ∈ Finset.Icc (lo p) (hi p), a i =
        (∑ i ∈ rootSet, a i)+∑ q ∈ all.filter (fun q => ¬ good q), ∑ i ∈ fiber q, a i := by
      rw [← sum_filter_add_sum_filter_not s (fun i => grid i ∈ C (block i))]
      change (∑ i ∈ rootSet, a i)+(∑ i ∈ regular, a i)-_ = _
      rw [hCReg,← sum_filter_add_sum_filter_not all good]
      have H : ∑ p ∈ pieces, ∑ i ∈ Finset.Icc (lo p) (hi p), a i =
          ∑ p ∈ pieces, ∑ i ∈ fiber p, a i :=
        sum_congr rfl (fun q hq => by rw [hI q (mem_filter.mp hq).1])
      rw [H]
      dsimp only [pieces]
      ring
    rw [hsplit]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) hU.le).trans ?_
    rw [add_div]
    have h₁ := (norm_sum_le rootSet a).trans
      (show ∑ i ∈ rootSet, ‖a i‖ ≤ (rootSet.card:ℝ) from by
        simpa only [sum_const,nsmul_eq_mul,mul_one] using
          (sum_le_sum (s := rootSet) (fun i hi' => hWeight i (mem_filter.mp hi').1)))
    have h₂ := div_le_div_of_nonneg_right (norm_sum_le (all.filter fun q => ¬good q)
      (fun q => ∑ i ∈ fiber q, a i)) hU.le
    rw [sum_div] at h₂
    have h₃ := sum_le_sum (s := all.filter fun q => ¬good q)
      (fun q hq => hBad q (mem_filter.mp hq).1 (mem_filter.mp hq).2)
    rw [sum_const,nsmul_eq_mul] at h₃
    have h₄ := (Nat.cast_le.mpr (Finset.card_le_card (filter_subset (fun q => ¬good q) all))).trans hCardAll
    refine (add_le_add (div_le_div_of_nonneg_right (h₁.trans hRoot) hU.le)
      ((h₂.trans h₃).trans (mul_le_mul_of_nonneg_right h₄ (by positivity)))).trans_eq ?_
    ring

end KAM.III
