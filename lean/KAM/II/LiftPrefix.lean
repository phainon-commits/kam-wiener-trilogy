import KAM.II.LiftBase

/-! Finite real inputs, including partial final dyadic bands. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

theorem shrink_solution {F u : Strip.Seq} {a b : ℝ}
    (h : Solution ω b F u) (hab : a ≤ b) :
    Solution ω a F u :=
  ⟨h.normalized,(h.mem.restrict hab).1,(h.deriv.restrict hab).1,
    (h.deriv.restrict hab).2.trans h.small,fun z hz => h.exact_eq z (hz.trans hab)⟩

theorem finite_prefix (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L) (hf : ‖f‖ ≤ Shell.small τ C r) (hp : proj L f = f) :
    Solution ω ((1/32:ℝ)/L) (Jet.unpack r f) (axis ω r s f) ∧
      size ((1/32:ℝ)/L) (D (axis ω r s f)) ≤ Shell.K τ C r * ‖f‖ := by
  obtain ⟨n,hn,hn'⟩ := dyadic_after hL
  let t := Shell.small τ C r
  have ht : 0 < t := Shell.small_pos τ h.positive r
  let x := t⁻¹ • f
  have hx : ‖x‖ ≤ 1 := by
    rw [show x = t⁻¹ • f by rfl,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos ht]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa using hf)
  have hz : Shell.RealParameter τ C r (t:ℂ) :=
    ⟨rfl,by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]⟩
  have he : t • Fit.pref (n+1) x = f := by
    rw [← map_smul, show t • x = f from smul_inv_smul₀ ht.ne' f]
    exact (congrArg (proj (Fit.size n)) hp.symm).trans ((proj_embed hn f).trans hp)
  have ha : axis ω r s f = Shell.branch ω τ C r (Jet.unpack r x) t (n+1) := by
    simpa only [he,axis] using h.actual_pref hw hx hs hz (n+1)
  have d : Shell.Data r (Jet.unpack r x) := Shell.from_unit r x hx
  have hu := (h.at_level d (hz.allowed (n+1))).1
  have h₁ : (t:ℂ) • Shell.cut (n+1) (Jet.unpack r x) = Jet.unpack r f := by
    rw [← Shell.pref_cut,← Shell.real_scalar,he]
  rw [h₁,← ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hu
  have hl := Shell.level_pos n
  have hw' : (1/32:ℝ)/L ≤ Shell.radius (Shell.level (n+1)/2) := by
    rw [Shell.radius,Shell.level_succ]
    rw [Shell.level_cast] at hn'
    rw [div_le_div_iff₀ (by positivity) hl]
    linarith
  refine ⟨shrink_solution hu.solution hw',((hu.solution.deriv.restrict hw').2.trans
    hu.slope).trans_eq ?_⟩
  rw [Shell.spent,← Shell.pref_cut,← Jet.unpack_norm,mul_assoc]
  congr 1
  rw [← Real.norm_of_nonneg ht.le,← norm_smul,he]

end KAM.II
