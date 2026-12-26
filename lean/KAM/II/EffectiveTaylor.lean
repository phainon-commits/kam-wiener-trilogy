import KAM.II.EffectiveLinear

/-! Comparison of a trial residual with the linearized source at a nearby true lift. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip Newton
variable {ω ρ R M ε η : ℝ} {F u v e x : Strip.Seq}

structure Smooth (R M : ℝ) (F : Strip.Seq) : Prop where
  nonneg : 0 ≤ M
  first : ∀ z ∈ tube R, ‖eval (D F) z‖ ≤ M
  second : ∀ z ∈ tube R, ‖eval (D (D F)) z‖ ≤ M

theorem Taylor_force (hF : Force F) (h : Smooth R M F) {z d : ℂ}
    (hz : z ∈ tube R) (hd : z+d ∈ tube R) :
    ‖Flux.rem (eval F) z d (eval (D F) z)‖ ≤ M * ‖d‖ * ‖d‖ := by
  have h₁ (y) (hy : y ∈ tube R) : HasDerivAt (eval F) (eval (D F) y) y :=
    (hF.1 (R+1)).hasDeriv (lt_of_le_of_lt hy (by linarith))
  have h₂ (y) (hy : y ∈ tube R) : HasDerivAt (eval (D F)) (eval (D (D F)) y) y :=
    (mem_D hF (R+1)).hasDeriv (lt_of_le_of_lt hy (by linarith))
  simpa using Newton.taylor (tube_convex _) h₁ h₂ h.second h.nonneg hz hd
    (show ‖eval (D F) z - eval (D F) z‖ ≤ 0 by simp)

theorem lin_bound (hF : Force F) (hu : Solution ω ρ F u) (hur : RealSeq u)
    (he : Mem ρ e) (he' : size ρ e ≤ ε) (h : Smooth R M F)
    (hr : 2*ρ ≤ R) :
    SupBound ρ ((4+M)*ε) (lin ω F u e) := by
  intro z hz
  have h₁ : lift u z ∈ tube R := (Shell.real_height hu hur hz).trans (by linarith)
  have hb := (he.eval_bound hz.le).trans he'
  have hp := (he.eval_bound (z := z+ω) (by simpa using hz.le)).trans he'
  have hm := (he.eval_bound (z := z-ω) (by simpa using hz.le)).trans he'
  rw [lin_eval hF hu.mem he ω hz.le]
  have h₂ := mul_le_mul (h.first _ h₁) hb (norm_nonneg _) h.nonneg
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) h₂).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith

theorem source_remainder (hF : Force F) (hu : Solution ω ρ F u) (hur : RealSeq u)
    (hv : Mem ρ v) (he : size ρ (u-v) ≤ ε) (h : Smooth R M F)
    (hr : 2*ρ+ε ≤ R) {z : ℂ} (hz : |z.im| < ρ) :
    ‖eval (compose F v) z - eval (secondDiff ω v) z -
      eval (lin ω F u (u-v)) z‖ ≤ M * ε * ε := by
  have hp := (abs_nonneg _).trans hz.le
  have h₀ := hu.exact_eq z hz.le
  have he' := ((hu.mem.sub hv).1.eval_bound hz.le).trans he
  have hε := (norm_nonneg _).trans he'
  have hh := Shell.real_height hu hur hz
  have hz₀ : lift u z ∈ tube R := hh.trans (by linarith)
  have hz₁ : lift u z + (-eval (u-v) z) ∈ tube R := by
    change |(lift u z + _).im| ≤ R
    rw [Complex.add_im,Complex.neg_im]
    have hm : |-(eval (u-v) z).im| ≤ ε := by
      rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans he'
    exact (abs_add_le _ _).trans ((add_le_add hh hm).trans (by linarith))
  have hb := Taylor_force hF h hz₀ hz₁
  rw [norm_neg] at hb
  refine le_trans (b:=‖Flux.rem (eval F) (lift u z) (-eval (u-v) z)
    (eval (D F) (lift u z))‖) ?_
    (hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left he' h.nonneg) he'
      (norm_nonneg _) (mul_nonneg h.nonneg hε)))
  rw [eval_compose hv (hF.1 _) hz.le,diff_eval hv ω hz.le,
    lin_eval hF hu.mem (hu.mem.sub hv).1 ω hz.le,Flux.rem,
    hu.mem.eval_sub hv (z:=z+ω) (by simpa using hz.le),
    hu.mem.eval_sub hv (z:=z-ω) (by simpa using hz.le),hu.mem.eval_sub hv hz.le,
    show lift u z + -(eval u z - eval v z) = z+eval v z by unfold Newton.lift;abel]
  apply le_of_eq
  congr 1
  unfold Flux.defect Newton.lift at h₀
  unfold Newton.lift
  linear_combination -h₀

theorem source_pair (hF : Force F) (hu : Solution ω ρ F u) (hur : RealSeq u)
    (hv : Mem ρ v) (he : size ρ (u-v) ≤ ε) (h : Smooth R M F)
    (hr : 2*ρ+ε ≤ R) (hp : 0 < ρ) (hx : Mem ρ x)
    (hx' : SupBound ρ η (x - compose F v)) (hη : 0 ≤ η) :
    SupPair ρ ((4+M)*ε + (η+M*ε*ε)) (η+M*ε*ε)
      (x - secondDiff ω v) (lin ω F u (u-v)) := by
  have hε := (size_nonneg _ _).trans he
  have hl := (hx.sub (mem_diff hv ω)).1
  have hm := lin_mem (ω:=ω) hp.le hF hu.mem (hu.mem.sub hv).1
  have hb := lin_bound hF hu hur (hu.mem.sub hv).1 he h (by linarith)
  have hn := h.nonneg
  have hg : SupBound ρ (η+M*ε*ε) ((x-secondDiff ω v) - lin ω F u (u-v)) := by
    intro z hz
    have ha := hx' z hz
    rw [hx.eval_sub (compose_bound hv hp.le (hF.1 _)).1 hz.le] at ha
    rw [hl.eval_sub hm hz.le,hx.eval_sub (mem_diff hv ω) hz.le]
    have hd := source_remainder hF hu hur hv he h hr hz
    refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans (add_le_add ha hd))
    congr 1;abel
  refine ⟨hl,hm,?_,fun z hz => (hb z hz).trans (le_add_of_nonneg_right (by positivity)),hg⟩
  intro z hz
  have hh := hg z hz
  rw [hl.eval_sub hm hz.le] at hh
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hh (hb z hz))

end KAM.II.Effective
