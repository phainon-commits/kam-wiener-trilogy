import KAM.I.FitCompact
import KAM.I.FitReality
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Relative compactness in the real zero-mean Wiener space. -/
noncomputable section
namespace KAM.I.Wiener
open Metric

theorem finite_range_proj (N : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (projLinear N)) := by
  let e : LinearMap.range (projLinear N) →ₗ[ℝ] (↥(indices N) → ℂ) :=
    { toFun := fun x i => x.val.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective e
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  apply lp.ext
  funext i
  by_cases hi : i.natAbs ≤ N
  · exact congrFun he ⟨i,(mem_indices N i).mpr hi⟩
  · obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    change (x.val.val i) = (y.val.val i)
    rw [← ha,← hb]
    change (proj N a).val i = (proj N b).val i
    rw [proj_apply,proj_apply,if_neg hi,if_neg hi]

variable {S : Set X}

theorem totallyBounded_proj (hb : Bornology.IsBounded S) (N : ℕ) :
    TotallyBounded (proj N '' S) := by
  let R := LinearMap.range (projLinear N)
  let : FiniteDimensional ℝ R := finite_range_proj N
  obtain ⟨b,hb⟩ := hb.subset_closedBall 0
  have h := (isCompact_closedBall (0:R) b).image (continuous_subtype_val (p := fun x => x ∈ R))
  apply h.totallyBounded.subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨⟨proj N x,⟨x,rfl⟩⟩,?_,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  exact (proj_norm N x).trans (by simpa using hb hx)

theorem isCompact_of_tails (hb : Bornology.IsBounded S)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x ∈ S, ‖x - proj N x‖ ≤ ε) :
    IsCompact (closure S) := by
  let : CompleteSpace X := Fit.closed_wiener.isComplete.completeSpace_coe
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := ht (ε/2) (by positivity)
  obtain ⟨T,hT,hcov⟩ := Metric.totallyBounded_iff.mp (totallyBounded_proj hb N) (ε/2)
    (by positivity)
  refine ⟨T,hT,?_⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_image_of_mem _ hx))
  refine Set.mem_iUnion₂.mpr ⟨y,hy,mem_ball.mpr ?_⟩
  have h : dist x (proj N x) ≤ ε/2 := by rw [dist_eq_norm]; exact hN x hx
  exact (dist_triangle x (proj N x) y).trans_lt (by linarith [mem_ball.mp hd])

theorem tails_of_isCompact (hc : IsCompact (closure S)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ∈ S, ‖x - proj N x‖ ≤ ε := by
  obtain ⟨N,hN⟩ := Fit.compact_tail hc hε
  cases N with
  | zero =>
    refine ⟨0,fun x hx => ?_⟩
    have he := hN x (subset_closure hx)
    rw [show Fit.pref 0 x = 0 by rfl,norm_zero] at he
    linarith [proj_sum 0 x,norm_nonneg (proj 0 x)]
  | succ i =>
    refine ⟨Fit.size i,fun x hx => ?_⟩
    have he : ‖x‖ - ‖proj (Fit.size i) x‖ ≤ ε := hN x (subset_closure hx)
    linarith [proj_sum (Fit.size i) x]

theorem relative_compact_iff (hb : Bornology.IsBounded S) :
    IsCompact (closure S) ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x ∈ S, ‖x - proj N x‖ ≤ ε :=
  ⟨tails_of_isCompact,isCompact_of_tails hb⟩

theorem compact_image_ball_iff {F : X → X} {B : ℝ}
    (hF : ∀ x, ‖x‖ ≤ 1 → ‖F x‖ ≤ B) :
    IsCompact (closure (F '' {x | ‖x‖ ≤ 1})) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x : X, ‖x‖ ≤ 1 → ‖F x - proj N (F x)‖ ≤ ε := by
  have hb : Bornology.IsBounded (F '' {x | ‖x‖ ≤ 1}) := by
    apply (Metric.isBounded_closedBall (x := (0:X)) (r := B)).subset
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact hF x hx
  rw [relative_compact_iff hb]
  simp only [Set.forall_mem_image,Set.mem_ofPred_eq]

theorem uniform_tails (hc : IsCompact (closure S)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ x ∈ S, ‖x - proj M x‖ ≤ ε := by
  obtain ⟨N,hN⟩ := tails_of_isCompact hc ε hε
  refine ⟨N,?_⟩
  intro M hM x hx
  have h := proj_norm N (proj M x)
  rw [Fit.nested hM] at h
  linarith [hN x hx,proj_sum N x,proj_sum M x]

end KAM.I.Wiener
