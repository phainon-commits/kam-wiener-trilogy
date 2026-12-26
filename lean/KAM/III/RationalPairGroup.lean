import KAM.III.RationalPairLaw

noncomputable section
namespace KAM.III
open KAM.I.Strip Finset Set Polynomial

theorem rational_group_from_interval_law {u v Jd : Seq} {χ : ℝ → ℝ}
    {P U z L M w γ n₀ C₀ C₁ : ℝ}
    (law : RationalIntervalLaw u v Jd P U L M χ) (hP : 1 ≤ P)
    {p : ℝ[X]} {target : ℚ → ℝ} {width : ℝ} {Q : Finset ℚ}
    {boundary : Finset ℝ} {grid : ℤ → ℝ} {l r : ℤ}
    (part : RationalBandPartition p target width Q boundary grid l r)
    (hg : StrictMono grid) (hgo : 0 ≤ grid l) (hg₁ : grid r ≤ 1)
    {D : ℕ} (hD : 0 < D) {S : Finset (ℕ×ℚ)}
    (shift : ℕ×ℚ → ℝ) (left right : (ℕ×ℚ) → (ℚ×ℕ) → ℝ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁) (hConst : rationalIntervalConstant M ≤ C₁)
    (hCN : C₀*(C₀+3) ≤ C₁-1)
    (hQ : (Q.card:ℝ) ≤ C₀*P^n₀) (hp : (p.natDegree:ℝ) ≤ P^(0.120:ℝ))
    (hBoundary : (boundary.card:ℝ) ≤ C₀*P^(0.120:ℝ))
    (hν : ∀ q ∈ S, 1 ≤ q.1 ∧ q.1 ≤ D ∧ q.2.den ∣ q.1)
    (hDen : ∀ q ∈ S, P^γ/C₁ ≤ (q.2.den:ℝ))
    (hLabels : ∀ q ∈ S, q.2 ∈ part.parts.image Prod.fst)
    (hClip : ∀ q ∈ S, ∀ i ∈ part.parts, i.1=q.2 →
      grid (part.lo i) ≤ left q i ∧ right q i ≤ grid (part.hi i))
    (geometry : ∀ q ∈ S, ∀ i ∈ part.parts, i.1=q.2 →
      RationalSignedIntervalData u v P U q.1 z (shift q) L M w γ n₀ (left q i) (right q i)) :
    let F := fun (ν : ℕ) (i : ℚ×ℕ) =>
      if hq : (ν,i.1) ∈ S then
        if hi : i ∈ part.parts then
          let d := geometry (ν,i.1) hq i hi rfl
          rationalIntervalValue u v Jd χ P U ν z (shift (ν,i.1)) L (left (ν,i.1) i) (right (ν,i.1) i) d.ledger.betaExp
        else 0
      else 0
    (∑ q ∈ S, ∑ i ∈ part.parts.filter (fun i => i.1=q.2), ‖F q.1 i‖)/(D:ℝ) ≤
      C₁^3*P^(-w-0.0002) := by
  classical
  dsimp only
  let F := fun (ν : ℕ) (i : ℚ×ℕ) =>
    if hq : (ν,i.1) ∈ S then
      if hi : i ∈ part.parts then
        let d := geometry (ν,i.1) hq i hi rfl
        rationalIntervalValue u v Jd χ P U ν z (shift (ν,i.1)) L (left (ν,i.1) i) (right (ν,i.1) i) d.ledger.betaExp
      else 0
    else 0
  let cost := fun q : ℕ×ℚ => ∑ i ∈ part.parts.filter (fun i => i.1=q.2), ‖F q.1 i‖
  change (∑ q ∈ S, cost q)/(D:ℝ) ≤ _
  refine rational_partition_group part hg hgo hg₁ hP hD hC₀ hC₁ hCN hQ hp hBoundary
    hν hDen hLabels F cost (fun _ _ => le_rfl) ?_
  intro q hq i hi hlabel
  have heq : (q.1,i.1)=q := Prod.ext rfl hlabel
  have hqi : (q.1,i.1) ∈ S := heq.symm ▸ hq
  let d := geometry (q.1,i.1) hqi i hi rfl
  have H := law _ _ _ _ _ _ _ _ d
  rw [show F q.1 i=rationalIntervalValue u v Jd χ P U q.1 z (shift (q.1,i.1)) L
      (left (q.1,i.1) i) (right (q.1,i.1) i) d.ledger.betaExp by simp only [F,dif_pos hqi,dif_pos hi,d]]
  refine H.trans ?_
  have hClip' := hClip (q.1,i.1) hqi i hi rfl
  exact mul_le_mul (mul_le_mul_of_nonneg_right hConst (by positivity))
    (add_le_add (sub_le_sub hClip'.2 hClip'.1) le_rfl)
    (add_nonneg (sub_nonneg.mpr d.ordered) (by positivity)) (by positivity)

end KAM.III
