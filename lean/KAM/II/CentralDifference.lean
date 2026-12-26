import KAM.II.CentralPeak

/-! The nonselected rows can be estimated by the ordinary distance
of the two phases. Only the selected row needs the unit-phase estimate. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip
variable {ω τ γ r s U D E : ℝ} {N L a : ℕ} {w : Window ω N} {f g : Strip.Seq}

theorem Anchor.variation (ha : Anchor ω r s N L a f) (hl : w.Far (r-s) L)
    (h : Assumptions ω τ γ r s) (hU : 0 ≤ U)
    (hf : Localized L U f) (hg : Localized L U g) (pf : Phase f) (pg : Phase g)
    (hne : NearPhase f g D) (hE : 0 ≤ E) (hp : ‖f a‖-‖g a‖ ≤ E) :
    centralValue ω r s N L f - centralValue ω r s N L g ≤
      bandMass r s*E + (neighborFactor r s*w.xi (r-s) L*D+broadFactor r s*U) := by
  let v : ℕ → ℝ := fun i => |‖f i‖-‖g i‖|
  let S := (centralBand L).erase a
  have hd : 0 ≤ D := (norm_nonneg _).trans (hne 0)
  have hv (i) (_ : i ∈ S) : 0 ≤ v i ∧ v i ≤ 1 ∧ v i ≤ D := by
    refine ⟨abs_nonneg _,abs_le.mpr ⟨?_,?_⟩,hne.distance pf pg i⟩
    · linarith [pg.coeff i,norm_nonneg (f i)]
    · linarith [pf.coeff i,norm_nonneg (g i)]
  have ht (i) (hi : i ∈ S) : |(i:ℝ)-L| * v i ≤ 2*U*L := by
    have hx := (Finset.mem_erase.mp hi).2
    have hu : v i ≤ ‖f i‖+‖g i‖ :=
      (abs_norm_sub_norm_le _ _).trans (norm_sub_le _ _)
    apply (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans
    rw [mul_add]
    linarith only [hf i hx,hg i hx]
  have hw : centralWeight ω r s N L a ≤ bandMass r s :=
    (Finset.single_le_sum (f := centralWeight ω r s N L)
      (fun i _ => weight_nonneg h _ _ i) ha.mem).trans (hl.total h)
  have hc := (mul_le_mul_of_nonneg_left hp (weight_nonneg h N L a)).trans
    (mul_le_mul_of_nonneg_right hw hE)
  rw [centralValue,centralValue,← Finset.sum_sub_distrib,← Finset.add_sum_erase _ _ ha.mem,← mul_sub]
  refine add_le_add hc (le_trans ?_ (ha.others hl h hf hU hd hv ht))
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (weight_nonneg h N L i)

end KAM.II
