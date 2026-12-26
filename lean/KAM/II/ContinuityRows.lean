import KAM.II.ContinuityMixed
import KAM.I.WienerCompact

/-! Uniform continuity and relative compactness both control rows of nearby responses. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Filter Topology
open Wiener (X L1 proj)

def StableRows (F : X → X) (T : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : ℕ in atTop, ∀ f g : X,
    ‖f‖ ≤ T → ‖g‖ ≤ T → ‖f-g‖ ≤ δ → ‖((F f).val - (F g).val) q‖ ≤ ε

variable {ω τ γ C r s T A q : ℝ} {F : X → X} {a b : X}

theorem uniform_rows (hu : UniformContinuousOn F (Metric.closedBall 0 T)) :
    StableRows F T := by
  intro ε he
  obtain ⟨d,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨d/2,by positivity,Eventually.of_forall ?_⟩
  intro q f g hf hg hfg
  have hi := hh f (by simpa using hf) g (by simpa using hg)
    (by rw [dist_eq_norm];linarith)
  rw [dist_eq_norm] at hi
  exact (Wiener.norm_apply_le ((F f).val-(F g).val) _).trans hi.le

theorem compact_rows (hc : IsCompact (closure (F '' Metric.closedBall 0 T))) :
    StableRows F T := by
  intro ε he
  obtain ⟨N,hN⟩ := Wiener.tails_of_isCompact hc (ε/2) (by positivity)
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_gt_atTop N] with q hq
  have hb (f : X) (hf : ‖f‖ ≤ T) : ‖(F f).val q‖ ≤ ε/2 := by
    have hi := (Wiener.norm_apply_le ((F f).val - (proj N (F f)).val) (q:ℤ)).trans
      (hN (F f) ⟨f,by simpa using hf,rfl⟩)
    rwa [lp.coeFn_sub,Pi.sub_apply,Wiener.proj_apply,if_neg (by omega),sub_zero] at hi
  intro f g hf hg _
  rw [lp.coeFn_sub,Pi.sub_apply,← add_halves ε]
  exact (norm_sub_le _ _).trans (add_le_add (hb f hf) (hb g hg))

theorem box_values (h : Box ω τ γ C r q 1 A a b) (hw : Irrational ω)
    (hs : 0 ≤ s) {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    h.difference s y x = A •
      ((actual ω r s ((x/(A*q)) • a + (y/A) • b)).val - (actual ω r s ((x/(A*q)) • a)).val) := by
  have hp := h.pos
  have hq := h.qpos
  have h1 := h.real_point hw hs (x := x/(A*q)) (y := y/A) (by positivity) (by positivity)
    (by rw [mul_div_cancel₀ _ (by positivity)];exact hx')
    (by rw [mul_one,mul_div_cancel₀ _ hp.ne'];exact hy')
  have h2 := h.real_point hw hs (x := x/(A*q)) (y := 0) (by positivity) le_rfl
    (by rw [mul_div_cancel₀ _ (by positivity)];exact hx') (by norm_num)
  rw [mul_div_cancel₀ _ (by positivity),mul_one,mul_div_cancel₀ _ hp.ne'] at h1
  rw [mul_div_cancel₀ _ (by positivity),mul_zero,Complex.ofReal_zero,zero_smul,add_zero] at h2
  rw [Box.difference,h1,h2,mul_one]

theorem StableRows.samples (hu : StableRows (actual ω r s) T)
    (hw : Irrational ω) (hs : 0 ≤ s) (hp : 0 < A) (ht : 1/A ≤ T)
    {x y ε : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (hy : 0 < y) (hy' : y ≤ 1/2)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (a b : X) (h : Box ω τ γ C r n 1 A a b), ‖b‖ ≤ 1 →
      ‖(h.difference s y x - h.difference s y 0) n‖ ≤ ε := by
  obtain ⟨δ,hδ,hq⟩ := hu (ε/(2*A)) (by positivity)
  filter_upwards [hq,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (x/A/δ))] with n hn hn'
  intro a b h hb
  have hpos := h.qpos
  let u := (x/(A*n)) • a
  let v := (y/A) • b
  have h₀ : ‖u‖ ≤ x/(A*n) := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) h.unit
  have h₁ : ‖u‖ ≤ δ := h₀.trans (by
    rw [← div_div,div_le_iff₀ hpos]
    exact (div_le_iff₀' hδ).mp hn')
  have h₂ : ‖u‖ ≤ (1/2)/A := h₀.trans (by
    rw [← div_div]
    exact (div_le_self (by positivity) (by linarith [h.hq])).trans
      (div_le_div_of_nonneg_right hx' hp.le))
  have h₃ : ‖v‖ ≤ (1/2)/A := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hb).trans
      (div_le_div_of_nonneg_right hy' hp.le)
  have h₄ : (1/2)/A + (1/2)/A ≤ T := by rw [← add_div];norm_num;simpa using ht
  have hm := hn (u+v) v ((norm_add_le _ _).trans ((add_le_add h₂ h₃).trans h₄))
    (by linarith [norm_nonneg u]) (by simpa using h₁)
  have hl := hn u 0 (by linarith [norm_nonneg v]) (by simp;linarith [norm_nonneg u])
    (by simpa using h₁)
  rw [box_values h hw hs hx.le hx' hy.le hy',← Complex.ofReal_zero,
    box_values h hw hs le_rfl (by norm_num) hy.le hy',zero_div,zero_smul,zero_add,
    ← smul_sub,sub_sub_sub_comm,row_smul,Real.norm_of_nonneg hp.le]
  rw [lp.coeFn_sub,Pi.sub_apply]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add hm hl)) hp.le).trans_eq (by field_simp;ring)

end KAM.II
