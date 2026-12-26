import KAM.III.SharpScoreRate
import KAM.III.ProfileTransitionLiftRetained
import KAM.III.CentralLow

/-! Specialization of the oscillatory estimate to actual translated columns. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {h : SparsePairs hw}

def retained (P Q : ℕ) (F : Strip.Seq) :=
  ∑ k ∈ shortRows P, w k*‖F ((Q:ℤ)+k*(P:ℤ))‖

theorem score_coefficient (hρ : 0 ≤ ρ) (hu : Mem ρ u) (hr : RealSeq u) (P Q L : ℕ) :
    (∑ k ∈ shortRows P, w k *
      ‖Positive.coefficient (Shell.realLift u) (fun _ => 1) L (Positive.row P Q k)‖) =
      retained P Q (carrier (L:ℤ) u) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Positive.row,mul_comm (P:ℤ),carrier_coefficient (hu.restrict hρ).1 hr]

theorem retained_score (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hft : ‖f‖ ≤ t)
    (ht : 0 < t) (ht' : t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ))
    (hT : clusterBudget (h.P j) (h.Q j) t ≤ (h.P j:ℝ)^(0.0001:ℝ))
    (hL : (L:ℝ) ≤ 2*h.Q j)
    {p : Phase} {R : ℝ → ℝ} {u : Strip.Seq} (hu : Mem 0 u) (hr : RealSeq u)
    (a : Split (h.P j) (h.Q j) L t ‖proj N f‖ u (initial ω (h.P j) f) p R) :
    (1-‖proj N f‖/t)*retained (h.P j) (h.Q j) (carrier (L:ℤ) u)+64*error (h.P j) ≤
      Profile.C (clusterBudget (h.P j) (h.Q j) t)+scoreLoss*error (h.P j) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hV := budget_pos hp hq ht
  have hx : ‖proj N f‖/t ≤ 1 := (div_le_one ht).mpr ((Wiener.proj_norm _ _).trans hft)
  have hb := score_rate p hp (split_size p hp hV hT hx a.cost)
  have hm := initial_mem h reg hf (h.P j)
  have hd := Flow.lift_jet_diff (by positivity) hm
  have hL' : (L:ℝ) ≤ 4*(h.P j:ℝ)^(1.72:ℝ) := by linarith only [hL,(h.Q_bounds j).2]
  have h₀ (x : ℝ) : HasDerivAt (Shell.realLift (initial ω (h.P j) f))
      (Flow.liftJet (initial ω (h.P j) f) 1 x) x := hd 0 x
  have hg := transition_lift_retained (L:=L) (h:=Shell.realLift u) p h₀ (hd 1) (hd 2)
    (lift_per _) a.cont hp (depth_pos hp) (h.Q j:ℤ)
    (by norm_num : (0:ℝ) ≤ 4) initialCost_pos.le (by norm_num : (0:ℝ) ≤ 5)
    hL' (initial_jet h reg hf hft ht') (scaled_card hp) hV (div_nonneg (norm_nonneg _) ht.le)
    hx (mul_nonneg relCost_nn (error_pos hp).le) a.cost
    (mul_nonneg remainderCost_pos.le (error_pos hp).le) a.rem a.eq
  rw [← score_coefficient le_rfl hu hr]
  apply (add_le_add hg (le_refl (64*error (h.P j)))).trans
  dsimp only [baseLoss] at hb
  dsimp only
  linarith only [hb]

end KAM.III.Sharp
