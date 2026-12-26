import KAM.II.ColumnSum

/-! A quantitative weighted diagonal approximation in terms of the
prefix inverse cost. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {ρ J σ M : ℝ} {u v b g : Strip.Seq}


theorem slope_carrier_sup {F : Strip.Seq} (hu : Solution ω ρ F u) (hreal : RealSeq u)
    (hL : 0 < L) (hρ : 2*ρ ≤ 1/L) :
    SupBound ρ (size ρ (D u)*Real.exp (4*Real.pi))
      (conv (D u) (carrier (L:ℤ) u)) := by
  intro z hz
  have hp := (abs_nonneg _).trans hz.le
  rw [hu.deriv.eval_conv (mem_carrier hu.mem hp _) hz.le, norm_mul,eval_carrier hu.mem _ hz.le]
  refine mul_le_mul (hu.deriv.eval_bound hz.le) ?_ (norm_nonneg _) (size_nonneg _ _)
  have hh : |(Newton.lift u z).im| ≤ 2/L :=
    (Shell.real_height hu hreal hz).trans
      ((by linarith : 2*|z.im| ≤ 1/L).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  refine (wave_norm hh _).trans_eq ?_
  rw [weight,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  congr 1
  field_simp
  norm_num

theorem column_diagonal {N : ℕ} (a : Assumptions ω τ γ r s)
    (h : Shell.Regime ω τ γ C r) (hL : 0 < L)
    (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f)
    (hc : SingleCost ω ((1/128:ℝ)/L) J) {z : ℂ} (hz : ‖z‖ = 1) :
    let u := axis ω r s f
    |‖column ω r s f (cosine L z hz)‖ -
      rho ω (r-s) N * centralValue ω r s N L (carrier (L:ℤ) u)| ≤
      1962 * Shell.conversion s * (4*(L:ℝ))^s * J^2 * Real.exp (4*Real.pi) *
        (L:ℝ)^(-r) * size ((1/32:ℝ)/L) (D u) := by
  let ρ := (1/32:ℝ)/L
  let σ := (1/128:ℝ)/L
  have hl : (1:ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have hr : 0 < ρ := by unfold ρ; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have h₁ : 2*σ < ρ := by
    unfold σ ρ
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have h₂ : ρ ≤ 1 := by
    unfold ρ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₃ : 2*ρ ≤ 1/L := by
    unfold ρ
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have he : (1/64:ℝ)/L = ρ-σ-σ := by unfold ρ σ; ring
  have h₄ : (1/64:ℝ)/L ≤ ρ := by rw [he]; linarith
  have hu := (finite_prefix h a.irr a.out hL hf hp).1
  obtain ⟨b,hb,hb',hinv,hn,hb₀⟩ := slope_reciprocal_small ω hr.le hu.deriv hu.small
  have hv : RealSeq (axis ω r s f) := (Jet.unpack_real _ _).2
  let u := axis ω r s f
  let H := cosine L z hz
  let v := column ω r s f H
  let G := compose (Jet.unpack r H) u
  have hH := cosine_proj hL z hz
  obtain ⟨hm,ht⟩ := source_sup hu hv hr h₃ (by positivity) (force_of_proj r hH)
  have hs : SupBound ρ (Real.exp (4*Real.pi) * (L:ℝ)^(-r)) G :=
    fun w hw => (ht w hw).trans (cosine_source r hL z hz)
  have hg := flat_error h hσ h₁ h₂ hc hm hs hu.deriv hu.small hb hb' hn hb₀
  have hv' := column_jacobi h a.irr a.out hL hf hp hH (hb.restrict h₄).1 hinv hn
  rw [← hv'] at hg
  let V := conv (D u) (carrier (L:ℤ) u)
  have hm' : Mem ρ V := (hu.deriv.product (mem_carrier hu.mem hr.le _) hr.le).1
  have hg' := flat_strip h hσ h₁ h₂ hc hm' (slope_carrier_sup hu hv hL h₃)
  have hw : ρ-σ-σ = Shell.radius (4*L) :=
    he.symm.trans (by unfold Shell.radius; ring)
  rw [hw] at hg hg'
  have h₅ : (Jet.unpack s v - flat ω G) 0 = 0 := by
    rw [Pi.sub_apply,(Jet.unpack_real _ _).1,flat,inverse_zero,sub_zero]
  have h₆ : flat ω V 0 = 0 := inverse_zero _ _ _
  have h₇ := Shell.poly_weight a.out (by positivity) hg.1 h₅
  have h₈ := Shell.poly_weight a.out (by positivity) hg'.1 h₆
  have hp₀ := Shell.conversion_pos a.out
  refine (diagonal_split (N := N) a hL hz hr hu.mem hu.deriv hv v h₇.1 h₈.1).trans ?_
  refine (add_le_add (h₇.2.trans (mul_le_mul_of_nonneg_left hg.2 (by positivity)))
    (mul_le_mul_of_nonneg_left (h₈.2.trans
      (mul_le_mul_of_nonneg_left hg'.2 (by positivity))) (by positivity))).trans_eq ?_
  unfold u ρ
  ring

end KAM.II
