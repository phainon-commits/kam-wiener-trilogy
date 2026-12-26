import KAM.III.FineTheorem
import KAM.III.SignedPhysicalProxy

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

theorem physicalMask_hit {ω ρ P U μ β δ ψ₁ ψ₂ w : ℝ} {F u : Strip.Seq}
    (h : Solution ω ρ F u) (hρ : 0 ≤ ρ) (g : FineGeometry P U μ δ ψ₁ ψ₂)
    (hβ : 0 ≤ β) (hw₁ : 1 ≤ w) (hbig : 320*w ≤ P^(0.25:ℝ))
    {χ : ℝ → ℝ} (hχ : ∀ x, 2 ≤ |x| → χ x=0) {x : ℝ}
    (hx : physicalMask χ u P U μ β δ ψ₁ ψ₂ w x ≠ 0) :
    let B := -(Real.log ψ₂-Real.log ψ₁)/δ
    |chordLog u δ x-B| ≤ 32*w*P^(-β) := by
  let B := -(Real.log ψ₂-Real.log ψ₁)/δ
  let η := P^(-β)
  let c := U*δ/P^μ*ψ₁/w
  have hp := zero_lt_one.trans_le g.p_ge
  have hw := zero_lt_one.trans_le hw₁
  have hδ := g.shift_pos
  have hψ₁ := (show (0:ℝ)<1/2 by norm_num).trans_le g.left.1
  have hψ₂ := (show (0:ℝ)<1/2 by norm_num).trans_le g.right.1
  have hc : 0 < c := div_pos ((by norm_num : (0:ℝ)<1/4).trans_le g.factor.1) hw
  have hη := Real.rpow_pos_of_pos hp (-β)
  have hEq : physicalMask χ u P U μ β δ ψ₁ ψ₂ w x=
      fineMask χ (physicalSlope u) c δ η x (chordLog u δ x-B) := by
    have H := exact_fine_mask_argument h hρ hδ hψ₁ hψ₂ (U := U) (ν := P^μ) (η := η) x
    unfold physicalMask fineMask
    congr 1
    have H' := congrArg (fun a : ℝ => a/w) H
    convert H'.symm using 1 <;> dsimp [η,c,B] <;> ring
  rw [hEq] at hx
  have hsmall := g.small_shift hβ hw₁ hbig
  have ht : 8*η/c ≤ 32*w*η := by
    have H := g.factor.1
    have hc' : c*w = U*δ/P^μ*ψ₁ := by dsimp [c]; field_simp [hw.ne']
    apply (div_le_iff₀ hc).2
    calc
      _ ≤ (32*(U*δ/P^μ*ψ₁))*η := by
        nlinarith only [mul_le_mul_of_nonneg_right H hη.le]
      _ = _ := by rw [← hc']; ring
  change |chordLog u δ x-B| ≤ 32*w*η
  by_contra! hq
  apply hx
  refine fineMask_zero (a := x) (b := x) (E := 0) (T := 8*η/c)
    hc hδ hη (by norm_num) (fun y _ => physicalSlope_ge h hρ y) ?_ ?_ hχ x ⟨le_rfl,le_rfl⟩ (chordLog u δ x-B) ?_
  · rw [sub_zero, mul_div_cancel₀ _ hc.ne']
  · rw [add_zero]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (show 8*η ≤ 10*η by linarith) hc.le) hδ.le).trans hsmall
  · rw [sub_zero]
    exact ht.trans hq.le

theorem physicalMask_enlarged_one {u : Strip.Seq} {P U μ β δ ψ₁ ψ₂ x : ℝ}
    {χ : ℝ → ℝ} (hχ : ∀ t, 2 ≤ |t| → χ t=0) (hOne : ∀ t, |t| ≤ 1 → χ t=1)
    (hx : physicalMask χ u P U μ β δ ψ₁ ψ₂ 1 x ≠ 0) :
    physicalMask χ u P U μ β δ ψ₁ ψ₂ 2 x=1 := by
  unfold physicalMask at hx ⊢
  apply hOne
  have h := lt_of_not_ge (fun he => hx (hχ _ he))
  rw [mul_comm (2:ℝ),← div_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [one_mul] at h
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2 (by linarith)

theorem fine_exponent_ledger (z : Ledger.Point) :
    cutoffExponent z.betaExp (z.mu/100000) = z.chiExp := by
  unfold cutoffExponent Ledger.Point.betaExp Ledger.Point.chiExp Ledger.Point.chi
  ring

def paperFineProduct (χ : ℝ → ℝ) (u : Strip.Seq)
    (P U μ β δ ψ₁ ψ₂ w θ x : ℝ) :=
  physicalMask χ u P U μ β δ ψ₁ ψ₂ w x*physicalMask χ u P U μ β δ ψ₁ ψ₂ w (x+θ)

def fineProductVariationConstant (K ε : ℝ) :=
    2*variationBound K (max 1 (256*4*(2/(1/2)+4))) ε

theorem physicalFine_pair_weights {ω C : ℝ} {hw : Irrational ω}
    (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ) {z : Ledger.Point} (hz : Ledger.Domain z)
    {ε δ ψ₁ ψ₂ θ : ℝ} (he : 0 < ε)
    (hδ : (h.U (j+1):ℝ)*δ/(h.P (j+1):ℝ)^(z.mu/100000) ∈ Icc (1/2:ℝ) 2)
    (hleft : ψ₁ ∈ Icc (1/2:ℝ) 2) (hright : ψ₂ ∈ Icc (1/2:ℝ) 2)
    (hbig : 640 ≤ (h.P (j+1):ℝ)^(0.25:ℝ))
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    (ht₀ : logTailConstant slowInverseConstant*‖f‖ ≤ 1/32)
    {l r K : ℝ} (hlr : l ≤ r) (hK : 0 ≤ K) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0) (hχ₁ : ∀ v, |v| ≤ 1 → χ v = 1)
    (hχB : ∀ v, |χ v| ≤ 1)
    (hχLip : ∀ v y, |χ v-χ y| ≤ K*|v-y|) :
    let P := (h.P (j+1):ℝ)
    let U := (h.U (j+1):ℝ)
    let u := axisPrefix ω f ⌊P^(0.49999:ℝ)⌋₊
    let B := -(Real.log ψ₂-Real.log ψ₁)/δ
    let A := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ
    let w := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 2 θ
    let H := r-l+P^(-z.countExp)
    let V := fineProductVariationConstant K ε * H*P^z.chiExp*P^ε
    (∀ x, |A x| ≤ 1) ∧
      (∀ x, A x ≠ 0 → w x=1) ∧
      (∀ x, w x ≠ 0 → |chordLog u δ x-B| ≤ 64*P^(-z.betaExp)) ∧
      (∀ x, A x ≠ 0 → |signedDifference θ (chordLog u δ) x| ≤ 64*P^(-z.betaExp)) ∧
      (∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation A n v ≤ V) ∧
      (∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation w n v ≤ V) := by
  let P := (h.P (j+1):ℝ)
  let U := (h.U (j+1):ℝ)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let B := -(Real.log ψ₂-Real.log ψ₁)/δ
  let A₀ := fun w => physicalMask χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ w
  let A := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 1 θ
  let w := paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ 2 θ
  let H := r-l+P^(-z.countExp)
  let V := fineProductVariationConstant K ε * H*P^z.chiExp*P^ε
  have hp : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hp (by norm_num))
  have hu := Relative.prefix_solution reg hw hf hN
  change Solution ω ((1/32:ℝ)/N) _ u at hu
  have hρ : 0 ≤ (1/32:ℝ)/N := by positivity
  have hβ : 0 ≤ z.betaExp := by
    have H := (Ledger.all_bounds hz).beta.1
    unfold Ledger.Point.betaExp
    linarith
  have g := fine_geometry_of_cell h j hz hδ hleft hright
  have ha0 (w : ℝ) (x : ℝ) : |A₀ w x| ≤ 1 := hχB _
  change (∀ x, |A x| ≤ 1) ∧ (∀ x, A x ≠ 0 → w x=1) ∧
    (∀ x, w x ≠ 0 → |chordLog u δ x-B| ≤ 64*P^(-z.betaExp)) ∧
    (∀ x, A x ≠ 0 → |signedDifference θ (chordLog u δ) x| ≤ 64*P^(-z.betaExp)) ∧
    (∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation A n v ≤ V) ∧
    (∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation w n v ≤ V)
  have hw₁ : 320*(1:ℝ) ≤ P^(0.25:ℝ) := (by norm_num : (320:ℝ)*1 ≤ 640).trans hbig
  have hw₂ : 320*(2:ℝ) ≤ P^(0.25:ℝ) := (by norm_num : (320:ℝ)*2 ≤ 640).trans hbig
  have hHit (w : ℝ) (hw : 1 ≤ w) (hw' : 320*w ≤ P^(0.25:ℝ)) (x : ℝ) (hx : A₀ w x ≠ 0) :
      |chordLog u δ x-B| ≤ 32*w*P^(-z.betaExp) :=
    physicalMask_hit hu hρ g hβ hw hw' hχ hx
  have hVar (w : ℝ) (hw : 1 ≤ w) (hw' : 320*w ≤ P^(0.25:ℝ)) :
      ∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) →
        partitionVariation (paperFineProduct χ u P U (z.mu/100000) z.betaExp δ ψ₁ ψ₂ w θ) n v ≤ V := by
    let J := variationBound K (max 1 (256*4*(2/(1/2)+4))) ε * P^ε * (1+P^z.chiExp*(r-l))
    have hA := (lem_paper_variation h reg j hz he hδ hleft hright hw hw' hf hf₁ ht₀ hlr hK χ hχ hχLip 0).2.1
    have hB := (lem_paper_variation h reg j hz he hδ hleft hright hw hw' hf hf₁ ht₀ hlr hK χ hχ hχLip θ).2.1
    have hCut : cutoffExponent (z.beta/100000) (z.mu/100000) = z.chiExp := fine_exponent_ledger z
    have hh₁ : ∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) → partitionVariation (A₀ w) n v ≤ J := by
      simpa only [A₀,J,u,N,P,U,Ledger.Point.betaExp,add_zero,hCut] using hA
    have hh₂ : ∀ n v, Monotone v → (∀ i, v i ∈ Icc l r) →
        partitionVariation (fun x => A₀ w (x+θ)) n v ≤ J := by
      simpa only [A₀,J,u,N,P,U,Ledger.Point.betaExp,hCut] using hB
    intro n v hv hs
    have H' := (product_variation hlr (ha0 w) (fun x => ha0 w (x+θ)) hh₁ hh₂).2 n v hv hs
    refine H'.trans ?_
    have hb := Ledger.signed_bounds hz
    have hThick : 1+P^z.chiExp*(r-l) ≤ H*P^z.chiExp := by
      have HH := thickness_scale (ell := r-l) hp (hb.count_taylor.trans hb.taylor_chi).le
      simpa only [mul_comm (r-l)] using HH
    let C₀ := variationBound K (max 1 (256*4*(2/(1/2)+4))) ε
    have hC₀ : 0 ≤ C₀ := by
      dsimp [C₀,variationBound]
      have := Slow.constant_pos 2
      have := Real.log_nonneg (le_max_left (1:ℝ) (256*4*(2/(1/2)+4)))
      have := Real.log_pos (by norm_num : (1:ℝ)<2)
      positivity
    calc
      J+J = 2*C₀*P^ε*(1+P^z.chiExp*(r-l)) := by dsimp [J,C₀]; ring
      _ ≤ 2*C₀*P^ε*(H*P^z.chiExp) := mul_le_mul_of_nonneg_left hThick (by positivity)
      _ = V := by dsimp [V,fineProductVariationConstant,C₀]; ring
  refine ⟨?_,?_,?_,?_,hVar 1 (by norm_num) hw₁,hVar 2 (by norm_num) hw₂⟩
  · intro x
    change |A₀ 1 x*A₀ 1 (x+θ)| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (ha0 1 x) (ha0 1 (x+θ)) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · intro x hx
    change A₀ 1 x*A₀ 1 (x+θ) ≠ 0 at hx
    change A₀ 2 x*A₀ 2 (x+θ)=1
    have h₁ : A₀ 2 x=1 := physicalMask_enlarged_one hχ hχ₁ (left_ne_zero_of_mul hx)
    have h₂ : A₀ 2 (x+θ)=1 := physicalMask_enlarged_one hχ hχ₁ (right_ne_zero_of_mul hx)
    rw [h₁,h₂,mul_one]
  · intro x hx
    change A₀ 2 x*A₀ 2 (x+θ) ≠ 0 at hx
    exact (hHit 2 (by norm_num) hw₂ x (left_ne_zero_of_mul hx)).trans_eq (by norm_num)
  · intro x hx
    change A₀ 1 x*A₀ 1 (x+θ) ≠ 0 at hx
    have H₀ := hHit 1 (by norm_num) hw₁ x (left_ne_zero_of_mul hx)
    have H₁ := hHit 1 (by norm_num) hw₁ (x+θ) (right_ne_zero_of_mul hx)
    unfold signedDifference
    have H := abs_sub (chordLog u δ (x+θ)-B) (chordLog u δ x-B)
    rw [sub_sub_sub_cancel_right] at H
    exact H.trans ((add_le_add H₁ H₀).trans_eq (by ring))
end KAM.III
