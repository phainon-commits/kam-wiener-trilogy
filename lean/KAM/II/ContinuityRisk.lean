import KAM.II.ActualRecovery
import KAM.II.ContinuityTail

/-! The two risk characterizations, independent of the column-comparison theorem. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Filter Topology Recovery
open Wiener (X proj)
variable {ω τ γ C r s t T : ℝ} {N : ℕ} {ok : X → Prop}

/-- Uniform convergence of the relative errors as the last observed index increases. -/
def VanishingRisk (R : ℕ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ t, 0 < t → t ≤ T → |R N t / t| ≤ ε

theorem risk_sandwich (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) (ho : ok 0)
    {f : X} (hf : ‖f‖ ≤ t) (hp : proj N f = 0) :
    ‖actual ω r s f - actual ω r s 0‖ / 2 ≤ actualJ ω r s N ok t ∧
    actualJ ω r s N ok t ≤ actualB ω r s N ok t := by
  obtain ⟨M,hM⟩ := actual_bounded a h ht hs
  have hz : feasible (proj N) ok t 0 := ⟨by simp [ht.le],by rw [map_zero];exact ho⟩
  have hm : ∀ g, feasible (proj N) ok t g →
      ‖actual ω r s g - actual ω r s (proj N g)‖ ≤ M+M :=
    fun g hg => (norm_sub_le _ _).trans (add_le_add (hM _ hg.1)
      (hM _ ((Wiener.proj_norm _ _).trans hg.1)))
  suffices h₁ : ‖actual ω r s f - actual ω r s 0‖ / 2 ≤ actualJ ω r s N ok t ∧
      actualJ ω r s N ok t ≤ actualB ω r s N ok t ∧ actualB ω r s N ok t ≤ M+M from
    ⟨h₁.1,h₁.2.1⟩
  apply sandwich hz hm
  intro A R hR
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
    (pair_le (f:=f) ⟨hf,by rw [hp];exact ho⟩ hz (by rw [hp,map_zero]) hR)

theorem kernel_to_B (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (hs : T ≤ small τ C r) (ho : ok 0)
    (hk : Tendsto (Strip.K ω (r-s)) atTop (𝓝 0)) :
    VanishingRisk (fun N => actualB ω r s N ok) T := by
  intro ε he
  filter_upwards [uniform_truncation a h hk he] with N hN
  intro t ht hT
  have hb := risk_sandwich a h ht (hT.trans hs) ho (by simpa using ht.le) (map_zero (proj N))
  have hn : 0 ≤ actualB ω r s N ok t :=
    (div_nonneg (norm_nonneg _) (by norm_num)).trans (hb.1.trans hb.2)
  rw [abs_of_nonneg (div_nonneg hn ht.le)]
  apply (div_le_iff₀ ht).mpr
  apply risk_le (show feasible (proj N) ok t 0 from
    ⟨by simpa using ht.le,by rw [map_zero];exact ho⟩)
  intro f hf
  rw [norm_sub_rev]
  exact (hN f (hf.1.trans (hT.trans hs))).trans (mul_le_mul_of_nonneg_left hf.1 he.le)

theorem B_to_J (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (hs : T ≤ small τ C r) (ho : ok 0)
    (hb : VanishingRisk (fun N => actualB ω r s N ok) T) :
    VanishingRisk (fun N => actualJ ω r s N ok) T := by
  intro ε he
  filter_upwards [hb ε he] with N hN
  intro t ht hT
  have hj := risk_sandwich a h ht (hT.trans hs) ho (by simpa using ht.le) (map_zero (proj N))
  have hn : 0 ≤ actualJ ω r s N ok t :=
    (div_nonneg (norm_nonneg _) (by norm_num)).trans hj.1
  rw [abs_of_nonneg (div_nonneg hn ht.le)]
  exact (div_le_div_of_nonneg_right hj.2 ht.le).trans ((le_abs_self _).trans (hN t ht hT))

theorem J_to_kernel (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (hT : 0 < T) (hs : T ≤ small τ C r) (ho : ok 0)
    (hj : VanishingRisk (fun N => actualJ ω r s N ok) T) :
    Tendsto (Strip.K ω (r-s)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := (hj (ε/4) (by positivity)).exists
  filter_upwards [eventually_gt_atTop N] with L hL
  let i : Hidden N := ⟨L,hL,1,norm_one⟩
  have hp : 0 < L := i.pos
  have hd := column_at a h hs i 0 (by simpa using hT.le) (map_zero _)
  have hu : ‖Hidden.v ω r s 0 i‖ ≤ ε/2 := by
    apply le_of_tendsto hd.tendsto_slope_zero_right.norm
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)] with t ht ht'
    have ht₀ : 0 < t := ht
    have ht₁ : t ≤ T := le_of_lt ht'
    have he : ‖t • i.H‖ ≤ t := by
      rw [norm_smul,Real.norm_of_nonneg ht₀.le]
      exact mul_le_of_le_one_right ht₀.le ((real_prefix N).unit i)
    have hb := (risk_sandwich a h ht₀ (ht₁.trans hs) ho he
      (show proj N (t • i.H) = 0 by rw [map_smul,(real_prefix N).low,smul_zero])).1
    have hm := (div_le_iff₀ ht₀).mp ((le_abs_self _).trans (hN t ht₀ ht₁))
    simp only [zero_add,zero_smul,add_zero,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht₀).le]
    exact (inv_mul_le_iff₀ ht₀).mpr (by linarith)
  rw [Real.dist_eq,sub_zero,abs_of_pos (Strip.K_pos a.irr (r-s) hp),
    ← show ‖Hidden.v ω r s 0 i‖ = Strip.K ω (r-s) L from cosine_gain h a.irr a.out hp 1 norm_one]
  exact hu.trans_lt (by linarith)

end KAM.II
