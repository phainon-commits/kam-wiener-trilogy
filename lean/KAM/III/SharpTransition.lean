import KAM.III.SharpRetainedScore
import KAM.III.SharpUnified

/-! Uniform nonlinear upper bound with observation-dependent transition. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile Filter

theorem adjusted_of_retained (hp : 0 < P) (hF : Energy F) (ht : 0 < t)
    {m : ℝ} (hm : 0 ≤ m) (hmt : m ≤ t)
    (hh : (1-m/t)*retained P Q F+64*error P ≤
      Profile.C (clusterBudget P Q t)+scoreLoss*error P) :
    Adjusted P Q F t m scoreLoss := by
  have hx : 0 ≤ 1-m/t := sub_nonneg.mpr ((div_le_one ht).mpr hmt)
  have hx' : 1-m/t ≤ 1 := sub_le_self _ (div_nonneg hm ht.le)
  intro s
  apply (mul_le_mul_of_nonneg_left (extend_score hp hF Q s) hx).trans
  rw [mul_add]
  exact (add_le_add (le_refl _) (mul_le_of_le_one_left
    (mul_nonneg (by norm_num) (error_pos hp).le) hx')).trans hh

theorem transition (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) : TransitionLaw h C := by
  refine ⟨scoreLoss,scoreLoss_pos.le,?_⟩
  filter_upwards [stages_late h] with j a
  intro N L t f hk hn ht hT ht' hft hf he hδ hh
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  obtain ⟨p,R,hs⟩ := a.split reg hk hn ht hT ht' hft hf he hδ hh
  have hv := (finite_prefix reg hw h.data.out (Nat.zero_lt_of_lt hn) hf he).1
  have hr : RealSeq (axis ω r 0 f) := (Jet.unpack_real _ _).2
  have hm := (hv.mem.restrict (by positivity : (0:ℝ) ≤ (1/32:ℝ)/L)).1
  exact adjusted_of_retained hp (carrier_energy hm hr le_rfl L)
    ht (norm_nonneg _) ((Wiener.proj_norm _ _).trans hft)
    (retained_score h reg hf hft ht ht' hT (hh.crude hδ) hm hr hs)

theorem upper_of_central (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hc : CentralThin h) : UpperLaw h C :=
  upper_of_focus h reg hc (transition h reg)

end KAM.III.Sharp
