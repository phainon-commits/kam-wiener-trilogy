import KAM.III.PairLoudInverseTrace
import KAM.III.PairLoudInverseBudget

noncomputable section
namespace KAM.III.History.Loud
open Filter
open scoped Topology

section
universe u
variable {ι : Type*} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- The same inverse profile works at every derivative order, by uniqueness. -/
theorem ProfilePower.inverse_profile {l : Filter ι} {U : ι → ℝ} {v : ι → E → ℝ}
    {ν : ι → E} {a b : ℝ} (hU : Tendsto U l atTop) (hv : ProfilePower l U v a)
    (hν : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ‖ν i‖ ≤ K*(U i)^b) (hab : a+b<0) :
    ∃ s : ι → E → ℝ, ProfilePower l U s a ∧
      ∀ᶠ i in l, (∀ x, s i x = -v i (inverseShift (ν i) (s i) x)) ∧
      ∀ η : E, (∀ x, v i (x+η)=v i x) → ∀ x, s i (x+η)=s i x := by
  classical
  obtain ⟨K,hK,hK'⟩ := hν
  have hp := hU.eventually (eventually_gt_atTop (0:ℝ))
  have hsmall (B : ℝ) (hB : 0 ≤ B) :
      ∀ᶠ i in l, B*(U i)^a*‖ν i‖ ≤ 1/2 := by
    have hBK : ScalarPower l U (fun i => B*K*(U i)^(a+b)) (a+b) :=
      ⟨B*K,mul_nonneg hB hK,hp.mono fun i hi => abs_of_nonneg (by positivity) |>.le⟩
    filter_upwards [hp,hK',hBK.eventually_small hU hab (by norm_num : (0:ℝ)<1/2)] with i hi hk hh
    have h := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ B*(U i)^a)
    refine h.trans ((le_abs_self _).trans_eq ?_ |>.trans hh)
    rw [Real.rpow_add hi]
    congr 1
    ring
  let P (i : ι) (s : E → ℝ) : Prop :=
    (∀ x, s x = -v i (inverseShift (ν i) s x)) ∧
    ∀ η : E, (∀ x, v i (x+η)=v i x) → ∀ x, s (x+η)=s x
  let s (i : ι) : E → ℝ := if hi : ∃ s, P i s then Classical.choose hi else 0
  have hs i (h : ∃ s, P i s) : P i (s i) := by
    unfold s
    rw [dif_pos h]
    exact Classical.choose_spec h
  have hEx : ∀ᶠ i in l, ∃ s, P i s := by
    obtain ⟨B,hB,hI⟩ := hv 1
    filter_upwards [hI,hsmall B hB] with i hI hS
    obtain ⟨s,hs,_,hper⟩ := profile_inverse_of_budget 0 _ hI hS
    exact ⟨s,hs,hper⟩
  refine ⟨s,?_,hEx.mono hs⟩
  intro n
  obtain ⟨C,hC,hInv⟩ := inverse_iterated_budget (E:=E) (n+1)
  obtain ⟨B,hB,hI⟩ := hv (n+1)
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [hI,hsmall B hB] with i hI hS
  obtain ⟨s',hs',hD,hper⟩ := profile_inverse_of_budget n _ hI hS
  have hi : ∃ S, P i S := ⟨s',hs',hper⟩
  have hEq : s i=s' := by
    have hd := hI.1.differentiable (by norm_cast)
    have hNorm (x : E) : ‖fderiv ℝ (v i) x‖ ≤ B*(U i)^a := by
      have H := hI.2 1 (by omega) x
      rwa [norm_iteratedFDeriv_one] at H
    have hD' (x : E) (t : ℝ) : HasDerivAt (fun q : ℝ => v i (x+q • ν i))
        (fderiv ℝ (v i) (x+t • ν i) (ν i)) t := by
      apply (hd _).hasFDerivAt.comp_hasDerivAt t
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (ν i) |>.const_add x)
    funext x
    have H := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hD' x t).hasDerivWithinAt)
      (fun t _ => (((fderiv ℝ (v i) _).le_opNorm (ν i)).trans
        (mul_le_mul_of_nonneg_right (hNorm _) (norm_nonneg _))).trans hS)
      (Set.mem_univ (s' x)) (Set.mem_univ (s i x))
    change ‖v i (inverseShift (ν i) (s i) x)-v i (inverseShift (ν i) s' x)‖ ≤ _ at H
    rw [show v i (inverseShift (ν i) (s i) x)= -s i x by rw [(hs i hi).1,neg_neg],
      show v i (inverseShift (ν i) s' x)= -s' x by rw [hs',neg_neg],
      show -s i x - -s' x=-(s i x-s' x) by ring,norm_neg] at H
    have he : |s i x-s' x| ≤ |s i x-s' x|/2 := by
      simpa only [Real.norm_eq_abs,div_eq_mul_inv,one_div,one_mul,mul_comm] using H
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith only [he]) (abs_nonneg _)))
  rw [hEq]
  have h := hInv (ν i) (v i) s' _ hI hD hS hs'
  exact ⟨h.1.of_le (by norm_cast; omega),fun j hj x => by
    rw [mul_assoc]
    exact h.2 j (by omega) x⟩

end
end KAM.III.History.Loud
