import KAM.III.RationalBandGrid
import KAM.III.RationalAllowances

noncomputable section
namespace KAM.III
open Finset Polynomial Set

structure RationalBandPartition (p : ℝ[X]) (B : ℚ → ℝ) (t : ℝ) (Q : Finset ℚ)
    (boundary : Finset ℝ) (grid : ℤ → ℝ) (l r : ℤ) where
  parts : Finset (ℚ×ℕ)
  lo : ℚ×ℕ → ℤ
  hi : ℚ×ℕ → ℤ
  count : parts.card ≤ Q.card*(2*p.natDegree+boundary.card+1)
  labels : ∀ k ∈ parts, k.1 ∈ Q
  ends : ∀ k ∈ parts, l ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ r
  band : ∀ k ∈ parts, ∀ x ∈ Set.Icc (grid (lo k)) (grid (hi k)),
    |p.eval x-B k.1| ≤ t ∧ x ∉ boundary
  disjoint : ∀ q ∈ parts, ∀ k ∈ parts, q ≠ k → hi q < lo k ∨ hi k < lo q
  exact_fiber : ∀ k ∈ parts,
    rationalBandGridFiber p (B k.1) t boundary grid (Finset.Icc l r) k.2 = Finset.Icc (lo k) (hi k)
  cover : ∀ q ∈ Q, ∀ i ∈ Finset.Icc l r, grid i ∉ rationalBandGridCuts p (B q) t boundary →
    |p.eval (grid i)-B q| ≤ t → ∃ k ∈ parts, k.1=q ∧ i ∈ Finset.Icc (lo k) (hi k)

def rationalBandPartition (p : ℝ[X]) (B : ℚ → ℝ) (t : ℝ) (Q : Finset ℚ)
    (boundary : Finset ℝ) (grid : ℤ → ℝ) (l r : ℤ) (hg : StrictMono grid)
    (hSep : ∀ q ∈ Q, ∀ k ∈ Q, q ≠ k → 2*t < |B q-B k|) :
    RationalBandPartition p B t Q boundary grid l r := by
  classical
  let S := Finset.Icc l r
  let C (q : ℚ) := rationalBandGridCuts p (B q) t boundary
  let good (q : ℚ) := S.filter (fun i => grid i ∉ C q ∧ |p.eval (grid i)-B q| ≤ t)
  let rank (q : ℚ) (i : ℤ) := cutRank (C q) (grid i)
  let inds (q : ℚ) := (good q).image (fun i => (q,rank q i))
  let pieces := Q.biUnion inds
  let F (k : ℚ×ℕ) := rationalBandGridFiber p (B k.1) t boundary grid S k.2
  have hlabel (k : ℚ×ℕ) (hk : k ∈ pieces) : k.1 ∈ Q := by
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq'
    exact hq
  have hne (k : ℚ×ℕ) (hk : k ∈ pieces) : (F k).Nonempty := by
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨hi₀,hi₁,hi₂⟩ := mem_filter.mp hi
    exact ⟨i,mem_filter.mpr ⟨hi₀,hi₁,rfl,hi₂⟩⟩
  let a (k : ℚ×ℕ) := if hk : k ∈ pieces then (F k).min' (hne k hk) else 0
  let b (k : ℚ×ℕ) := if hk : k ∈ pieces then (F k).max' (hne k hk) else 0
  have ha (k : ℚ×ℕ) (hk : k ∈ pieces) : a k ∈ F k := by
    simp only [a,dif_pos hk]
    exact (F k).min'_mem _
  have hb (k : ℚ×ℕ) (hk : k ∈ pieces) : b k ∈ F k := by
    simp only [b,dif_pos hk]
    exact (F k).max'_mem _
  have hbounds (k : ℚ×ℕ) (hk : k ∈ pieces) {i : ℤ} (hi : i ∈ F k) :
      i ∈ Finset.Icc (a k) (b k) := by
    apply Finset.mem_Icc.mpr
    simp only [a,b,dif_pos hk]
    exact ⟨Finset.min'_le _ _ hi,Finset.le_max' _ _ hi⟩
  have hEnds (k : ℚ×ℕ) (hk : k ∈ pieces) : l ≤ a k ∧ a k ≤ b k ∧ b k ≤ r :=
    ⟨(Finset.mem_Icc.mp (mem_filter.mp (ha k hk)).1).1,
      (Finset.mem_Icc.mp (hbounds k hk (ha k hk))).2,
      (Finset.mem_Icc.mp (mem_filter.mp (hb k hk)).1).2⟩
  have hband (k : ℚ×ℕ) (hk : k ∈ pieces) :=
    rationalBandGridFiber_interval hg (ha k hk) (hb k hk) (hEnds k hk).2.1
  refine ⟨pieces,a,b,?_,hlabel,hEnds,fun k hk => (hband k hk).2,?_,?_,?_⟩
  · have hCount (q : ℚ) : (inds q).card ≤ 2*p.natDegree+boundary.card+1 := by
      have H := rationalBandGridFiber_card_ranks p (B q) t boundary grid S
      have he : inds q=((good q).image (rank q)).image (fun k => (q,k)) := by
        rw [Finset.image_image]
        rfl
      rw [he]
      exact (Finset.card_image_le).trans H
    have h := Finset.card_biUnion_le (s := Q) (t := inds)
    have hSum := Finset.sum_le_sum (s := Q) (g := fun _ => 2*p.natDegree+boundary.card+1)
      (fun q _ => hCount q)
    exact h.trans (by simpa [sum_const,nsmul_eq_mul] using hSum)
  · intro q hq k hk hneq
    by_contra! hOverlap
    let i := max (a q) (a k)
    have hiq : i ∈ Finset.Icc (a q) (b q) := by
      exact Finset.mem_Icc.mpr ⟨le_max_left _ _,max_le (hEnds q hq).2.1 hOverlap.1⟩
    have hik : i ∈ Finset.Icc (a k) (b k) := by
      exact Finset.mem_Icc.mpr ⟨le_max_right _ _,max_le hOverlap.2 (hEnds k hk).2.1⟩
    obtain ⟨_,_,hrq,hv₁⟩ := mem_filter.mp ((hband q hq).1 i hiq)
    obtain ⟨_,_,hrk,hv₂⟩ := mem_filter.mp ((hband k hk).1 i hik)
    by_cases he : q.1=k.1
    · apply hneq
      apply Prod.ext he
      exact hrq.symm.trans (by simpa only [he] using hrk)
    · have hD := rationalBands_disjoint (f := fun x => p.eval x) (hSep q.1 (hlabel q hq) k.1 (hlabel k hk) he)
      exact Set.disjoint_left.mp hD (show |p.eval (grid i)-B q.1| ≤ t from hv₁)
        (show |p.eval (grid i)-B k.1| ≤ t from hv₂)
  · intro k hk
    ext i
    exact ⟨hbounds k hk,(hband k hk).1 i⟩
  · intro q hq i hi hcut hval
    let k := (q,rank q i)
    have hk : k ∈ pieces := mem_biUnion.mpr ⟨q,hq,mem_image.mpr ⟨i,
      mem_filter.mpr ⟨hi,hcut,hval⟩,rfl⟩⟩
    exact ⟨k,hk,rfl,hbounds k hk (mem_filter.mpr ⟨hi,hcut,rfl,hval⟩)⟩

end KAM.III
