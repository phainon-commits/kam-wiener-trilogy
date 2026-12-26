import KAM.II.ColumnFinite
import KAM.II.ContinuityTail
import KAM.II.RecoveryPrefix
import KAM.I.WienerCompact

/-! Lipschitz control after fixing a prefix. No uniformity in the prefix length is needed. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Filter Topology
open Wiener (X proj)
variable {ω τ γ C r s T : ℝ} {L : ℕ}

theorem finite_lip_of (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (hL : 0 < L) {B : ℝ}
    (hh : ∀ f H : X, ‖f‖ ≤ small τ C r →
      proj L f = f → proj L H = H → ‖column ω r s f H‖ ≤ B * ‖H‖) :
    ∀ f g : X, ‖f‖ ≤ small τ C r → ‖g‖ ≤ small τ C r →
      ‖actual ω r s (proj L f) - actual ω r s (proj L g)‖ ≤ B * ‖proj L f - proj L g‖ := by
  intro f g hf hg
  let H := proj L f - proj L g
  let x := fun t : ℝ => proj L g + t • H
  have hH : proj L H = H := by unfold H;rw [map_sub,Fit.nested le_rfl,Fit.nested le_rfl]
  have hp (t) : proj L (x t) = x t := by
    unfold x;rw [map_add,map_smul,Fit.nested le_rfl,hH]
  have hx (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖x t‖ ≤ small τ C r := by
    rw [show x t = (1-t) • proj L g + t • proj L f by unfold x H;rw [smul_sub,sub_smul,one_smul];abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left ((Wiener.proj_norm _ _).trans hg) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left ((Wiener.proj_norm _ _).trans hf) ht.1)).trans_eq (by ring)
  have hd (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun y => actual ω r s (x y)) (column ω r s (x t) H) t :=
    Recovery.shift_deriv (column_derivative h a.irr a.out hL (hx t ht) (hp t) hH)
  have hu := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => hh _ _ (hx t ht) (hp t) hH)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [x,H,one_smul,add_sub_cancel,zero_smul,add_zero,sub_zero,norm_one,mul_one] using hu

theorem finite_lip (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ f g : X, ‖f‖ ≤ small τ C r → ‖g‖ ≤ small τ C r →
      ‖actual ω r s (proj L f) - actual ω r s (proj L g)‖ ≤ B * ‖proj L f - proj L g‖ := by
  obtain ⟨B,hB,hh⟩ := column_bounded h a.irr a.out L hL
  exact ⟨B,hB,finite_lip_of a h hL hh⟩

def PrefixControl (F : X → X) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ f g : X, ‖f‖ ≤ T → ‖g‖ ≤ T →
    dist (proj L f) (proj L g) < δ → dist (F f) (F g) < ε

theorem kernel_control (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (hT : 0 < T) (hs : T ≤ small τ C r)
    (hk : Tendsto (Strip.K ω (r-s)) atTop (𝓝 0)) : PrefixControl (actual ω r s) T := by
  intro ε hε
  obtain ⟨L,hL,hp⟩ := ((uniform_truncation a h hk
    (show 0 < ε/4/T by positivity)).and (eventually_gt_atTop 0)).exists
  obtain ⟨B,hB,hh⟩ := finite_lip a h hp
  refine ⟨L,ε/4/B,by positivity,?_⟩
  intro f g hf hg he
  have hb (x : X) (hx : ‖x‖ ≤ T) :
      dist (actual ω r s (proj L x)) (actual ω r s x) ≤ ε/4 := by
    rw [dist_eq_norm]
    exact (hL x (hx.trans hs)).trans ((mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ ε/4/T)).trans_eq (div_mul_cancel₀ _ hT.ne'))
  have hd : dist (actual ω r s (proj L f)) (actual ω r s (proj L g)) < ε/4 := by
    rw [dist_eq_norm] at he ⊢
    exact (hh f g (hf.trans hs) (hg.trans hs)).trans_lt ((lt_div_iff₀' hB).mp he)
  have hf' := hb f hf
  rw [dist_comm] at hf'
  exact (dist_triangle _ (actual ω r s (proj L f)) _).trans_lt (by
    linarith [hb g hg,dist_triangle (actual ω r s (proj L f))
      (actual ω r s (proj L g)) (actual ω r s g)])

variable {F : X → X}
theorem PrefixControl.uniform (h : PrefixControl F T) :
    UniformContinuousOn F (Metric.closedBall 0 T) := by
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨L,d,hd,hh⟩ := h ε hε
  refine ⟨d,hd,?_⟩
  intro f hf g hg hfg
  apply hh f g (by simpa using hf) (by simpa using hg)
  rw [dist_eq_norm,← map_sub]
  exact (Wiener.proj_norm _ _).trans_lt (by rwa [dist_eq_norm] at hfg)

theorem PrefixControl.compact (h : PrefixControl F T) :
    IsCompact (closure (F '' Metric.closedBall 0 T)) := by
  let : CompleteSpace X := Fit.closed_wiener.isComplete.completeSpace_coe
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨L,d,hd,hh⟩ := h ε hε
  obtain ⟨U,hU,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded
    (Wiener.totallyBounded_proj (Metric.isBounded_closedBall (x := (0:X)) (r := T)) L) d hd
  refine ⟨F '' U,hfin.image _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_image_of_mem _ hx))
  obtain ⟨g,hg,rfl⟩ := hU hy
  refine Set.mem_iUnion₂.mpr ⟨_,Set.mem_image_of_mem _ hy,Metric.mem_ball.mpr ?_⟩
  apply hh _ _ (by simpa using hx) ((Wiener.proj_norm _ _).trans (by simpa using hg))
  rw [Fit.nested le_rfl]
  exact Metric.mem_ball.mp he

end KAM.II
