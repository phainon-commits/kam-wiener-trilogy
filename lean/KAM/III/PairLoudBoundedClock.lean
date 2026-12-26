import KAM.III.PairLoudCellIndex
import KAM.III.PairLoudExpTails
import KAM.III.PairLoudPathDifference

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Set Filter
open scoped Topology

/-- Fixed smooth extension of the coordinate on the interval containing the support. -/
def boundedClock (y : ℝ) : ℝ := y*interior (-1) 0 1 2 y

theorem boundedClock_on {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : boundedClock y=y := by
  unfold boundedClock
  rw [interior_one (by norm_num) (by norm_num) hy,mul_one]

theorem compact_scalar_budget {f : ℝ → ℝ} {n : ℕ} {a b : ℝ}
    (hf : ContDiff ℝ n f) (hs : ∀ x, x ≤ a ∨ b ≤ x → f x=0) :
    ∃ C : ℝ, 1 ≤ C ∧ IteratedBudget n C f := by
  have hC (j : ℕ) (hj : j ≤ n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
    have hc := (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm
    obtain ⟨B,hB⟩ := IsCompact.bddAbove (isCompact_Icc.image hc)
    refine ⟨max 0 B,le_max_left _ _,fun x => ?_⟩
    by_cases hx : x ∈ Icc a b
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
    · have hS : f =ᶠ[𝓝 x] (fun _ => 0) := by
        by_cases hy : a ≤ x
        · have hk : b<x := lt_of_not_ge (fun hk => hx ⟨hy,hk⟩)
          filter_upwards [Ioi_mem_nhds hk] with x hx
          exact hs x (.inr hx.le)
        · filter_upwards [Iio_mem_nhds (lt_of_not_ge hy)] with x hx
          exact hs x (.inl hx.le)
      rw [(hS.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
      cases j with
      | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; exact le_max_left _ _
      | succ j => simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; exact le_max_left _ _
  classical
  let M (j : ℕ) := if hj : j ≤ n then (hC j hj).choose else 0
  have hN j : 0 ≤ M j := by
    unfold M
    split
    · exact (hC j ‹j ≤ n›).choose_spec.1
    · exact le_rfl
  refine ⟨1+∑ j ∈ Finset.range (n+1), M j,le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hN j),
    hf,fun j hj x => ?_⟩
  have H := (hC j hj).choose_spec.2 x
  have hM : M j=(hC j hj).choose := dif_pos hj
  rw [← hM] at H
  exact H.trans ((Finset.single_le_sum (fun i _ => hN i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (by linarith))

theorem boundedClock_budget (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ IteratedBudget n C boundedClock := by
  apply compact_scalar_budget (a:=(-1:ℝ)) (b:=2)
  · exact contDiff_id.mul (interior_contDiff ..)
  · intro x hx
    rw [boundedClock,interior_zero (by norm_num) (by norm_num) hx,mul_zero]

namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

def fastCoordinate (c : CellIndex hw A) (t : ℝ) :=
  boundedClock t+c.index.fast (boundedClock t)

def localV (c : CellIndex hw A) (t : ℝ) := c.fastCoordinate t/c.u

theorem boundedClock_power : Jets (fun (_ : CellIndex hw A) => boundedClock) 0 := by
  intro n
  obtain ⟨C,hC,h⟩ := boundedClock_budget n
  exact ⟨C,zero_le_one.trans hC,Eventually.of_forall (fun _ => by simpa only [Real.rpow_zero,mul_one] using h)⟩

theorem normalized_clock_power (hA : 1 ≤ A) : Jets (fastCoordinate : CellIndex hw A → ℝ → ℝ) 0 := by
  have H := (pull_jets (ProfileIndex.fastJets (hw:=hw) hA).1).along_small_path large boundedClock_power
    (by norm_num) (fun _ => 0)
  have H' := boundedClock_power.add (H.weaken large (by norm_num : (-0.018:ℝ)≤0))
  simp only [zero_add] at H'
  exact H'

theorem localV_power (hA : 1 ≤ A) : Jets (localV : CellIndex hw A → ℝ → ℝ) (-1) := by
  have H := (normalized_clock_power (hw:=hw) hA).const_smul pos (pull_scalar ProfileIndex.inv_U_pow)
  change Jets (fun (c : CellIndex hw A) t => c.fastCoordinate t/c.u) (-1)
  simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm,add_zero] using H

theorem localV_agrees (c : CellIndex hw A) {t : ℝ} (ht : t ∈ Icc (0.2:ℝ) 0.75) :
    c.localV t=ψ c.p.tune.ratio c.p.tune.b c.p.tune.U (t/c.u) := by
  have hU : c.p.tune.U=c.u := by rw [c.p.alignU,c.index.lift.center]; rfl
  have h0 : c.u ≠ 0 := hU ▸ c.p.tune.Upos.ne'
  have hfr : Int.fract t=t := Int.fract_eq_self.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  rw [localV,fastCoordinate,boundedClock_on ⟨by linarith only [ht.1],by linarith only [ht.2]⟩,
    ProfileIndex.fast,fastChart_exact (by rwa [hfr]),hfr,fastDisplacement,hU]
  field_simp
  ring

def initialAngles (c : CellIndex hw A) : Angles := c.p.anglePath ((c.n:ℝ)/c.u)

def pathOffset (c : CellIndex hw A) (t : ℝ) : Angles := c.localV t • c.p.anglePath 1

def localAngles (c : CellIndex hw A) (t : ℝ) : Angles := c.initialAngles+c.pathOffset t

theorem pathOffset_power (hA : 1 ≤ A) : Jets (pathOffset : CellIndex hw A → ℝ → Angles) 0 := by
  have H := (localV_power (hw:=hw) hA).scalar_vector (v:=fun c : CellIndex hw A => c.p.anglePath 1) pos (pull_scalar (f:=fun i : ProfileIndex hw A => ‖i.p.anglePath 1‖) (ProfileIndex.axes_power (hw:=hw) (A:=A)).1)
  rw [neg_add_cancel] at H
  exact H

theorem localAngles_exact (c : CellIndex hw A) {t : ℝ} (ht : t ∈ Icc (0.2:ℝ) 0.75) :
    c.localAngles t=c.p.anglePath (c.p.fastLift smoothShapes (((c.n:ℝ)+t)/c.u)) := by
  have hU : c.p.tune.U=c.u := by rw [c.p.alignU,c.index.lift.center]; rfl
  have ht' : c.p.tune.U*(t/c.u) ∈ Icc (0.2:ℝ) 0.75 := by
    rwa [hU,mul_div_cancel₀ _ (hU ▸ c.p.tune.Upos.ne')]
  rw [← hU] at ht'
  have hv := c.localV_agrees ht
  rw [hU] at hv
  rw [add_div,← hU,c.p.fastLift_cell c.n (t/c.p.tune.U) ht',c.p.anglePath_add,hU,
    ← hv]
  rfl

end CellIndex
end KAM.III.History.LoudPhase
