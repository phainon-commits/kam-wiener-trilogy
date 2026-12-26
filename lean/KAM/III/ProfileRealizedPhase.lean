import KAM.III.ProfilePhaseIntegrate
import KAM.III.ProfilePhaseEval
import KAM.III.ProfilePhaseStrip
import KAM.III.ProfilePreliminaryAxis

/-! The observed background force realizes both prescribed displacement phases. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

theorem realized_profile_phase {ω C Q L ε a A B : ℝ} {P D D₁ M S : ℕ}
    (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω)
    (hP : 0 < P) (hQ : 0 < Q) (hL : Q ≤ L) (hS : 0 < S)
    (hDS : P*D₁ ≤ S) (hMS : M ≤ S)
    (herr : err ω (P:ℤ) ≤ Q⁻¹) (p : Phase)
    (hdeg : ∀ j : ℤ, D₁ < j.natAbs → p.seq j=0)
    {G₀ : X} (hG₀ : proj M G₀=G₀)
    (hB : 0 ≤ B)
    (hInit : ∀ x : ℝ,
      |Shell.realLift (axis ω r 0 G₀) x-preliminaryLift a ε D x| ≤ B)
    (hFit : ‖G₀‖+2*Real.pi*(P:ℝ)^r/Q^3*p.cost ≤ Shell.small 2 C r)
    (hMass : Shell.K 2 C r*(‖G₀‖+2*Real.pi*(P:ℝ)^r/Q^3*p.cost) ≤ A)
    {J : ℝ} (hc₁ : SingleCost ω ((1/128:ℝ)/S) J) (hc₂ : SingleCost ω ((1/512:ℝ)/S) J) :
    ∃ G : X, proj S G=G ∧ ‖G‖ ≤ ‖G₀‖+2*Real.pi*(P:ℝ)^r/Q^3*p.cost ∧
      ∀ x : ℝ,
        |Shell.realLift (axis ω r 0 G) x-preliminaryLift a ε D x-
            p.val ((P:ℝ)*x)/(2*Real.pi*L)| ≤
          let M₁ := (Real.exp (4*Real.pi)*(2*Real.pi)/Q^3)*p.cost
          let V := B+|a| /2+120*J^2*M₁+((1/128:ℝ)/S)*A
          B+J^2*M₁*(1960*A+120*(S:ℝ)*V) := by
  obtain ⟨H,hH,hHp,_,hHm⟩ := phase_force_pack hP hQ hL herr p hdeg
  let G := G₀+H
  let M₁ := (Real.exp (4*Real.pi)*(2*Real.pi)/Q^3)*p.cost
  have hM₁ : 0 ≤ M₁ := by unfold M₁; positivity [p.cost_nonneg]
  have hG₀p : proj S G₀=G₀ := by simpa only [hG₀] using proj_embed hMS G₀
  have hHSp : proj S H=H := by simpa only [hHp] using proj_embed hDS H
  have hM : size (2/S) (Jet.unpack r H) ≤ M₁ := by
    rw [hH]
    exact phase_force_strip_cost hP hS hDS hQ hL herr p hdeg
  have hA : 0 ≤ A := (mul_nonneg ((Shell.K_pos 2 reg.positive r).le)
    (by positivity [p.cost_nonneg] : 0 ≤ ‖G₀‖+2*Real.pi*(P:ℝ)^r/Q^3*p.cost)).trans hMass
  have hAxis (x : ℝ) : |Shell.realLift (axis ω r 0 G₀) x-x| ≤ B+|a| /2 := by
    have he : Shell.realLift (axis ω r 0 G₀) x-x =
        (Shell.realLift (axis ω r 0 G₀) x-preliminaryLift a ε D x)+
          (a*smoothSaw ε ((D:ℝ)*x)) := by unfold preliminaryLift; ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add (hInit x) ?_)
    rw [abs_mul,div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left (smoothSaw_bound ε ((D:ℝ)*x)) (abs_nonneg a)
  have hI := integrate_phase_force reg hw hS hG₀p hHSp
    ((add_le_add_right hHm _).trans hFit) hc₁ hc₂ hAxis
    ((mul_le_mul_of_nonneg_left (add_le_add_right hHm _) ((Shell.K_pos 2 reg.positive r).le)).trans hMass)
  have hI' : ‖Shell.actual ω r 0 G-Shell.actual ω r 0 G₀-column ω r 0 0 H‖ ≤
      J^2*M₁*(1960*A+120*(S:ℝ)*(B+|a| /2+120*J^2*M₁+((1/128:ℝ)/S)*A)) := by
    let m := size (2/S) (Jet.unpack r H)
    have hm : 0 ≤ m := size_nonneg _ _
    have hJ : J^2*m ≤ J^2*M₁ := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    have hV : B+|a|/2+120*J^2*m+((1/128:ℝ)/S)*A ≤
        B+|a|/2+120*J^2*M₁+((1/128:ℝ)/S)*A := by
      have h120 := mul_le_mul_of_nonneg_left hJ (by norm_num : (0:ℝ) ≤ 120)
      linarith only [h120]
    have hV₀ : 0 ≤ B+|a|/2+120*J^2*m+((1/128:ℝ)/S)*A := by positivity
    have hF : 1960*A+120*(S:ℝ)*(B+|a|/2+120*J^2*m+((1/128:ℝ)/S)*A) ≤
        1960*A+120*(S:ℝ)*(B+|a|/2+120*J^2*M₁+((1/128:ℝ)/S)*A) :=
      add_le_add (le_refl (1960*A))
        (mul_le_mul_of_nonneg_left hV (show 0 ≤ 120*(S:ℝ) by positivity))
    exact hI.trans (mul_le_mul hJ hF
      (add_nonneg (by positivity) (mul_nonneg (by positivity) hV₀)) (by positivity))
  have hFlat := column_flat reg hw le_rfl hS hHSp
  change Jet.unpack 0 (column ω r 0 0 H)=flat ω (Jet.unpack r H) at hFlat
  rw [hH,flat_delta_identity hw (phaseDisplacement_zero P L p)] at hFlat
  refine ⟨G,by change proj S (G₀+H)=G₀+H; rw [map_add,hG₀p,hHSp],(norm_add_le _ _).trans (add_le_add_right hHm _),?_⟩
  intro x
  let R := Shell.actual ω r 0 G-Shell.actual ω r 0 G₀-column ω r 0 0 H
  have hCoeff (v : X) : Strip.Mem 0 (Jet.unpack 0 v) := by
    unfold Strip.Mem Strip.mass
    simp only [Strip.weight,zero_mul,mul_zero,Real.exp_zero,one_mul]
    change Summable (fun k => ‖Wiener.coeff (Wiener.weight 0) v.val k‖)
    simpa only [Wiener.Mem,Wiener.weight,Real.rpow_zero,one_mul] using
      Wiener.mem_coeff (Wiener.weight_pos 0) v.val
  have he : (eval (Jet.unpack 0 R) x).re =
      Shell.realLift (axis ω r 0 G) x-Shell.realLift (axis ω r 0 G₀) x-
        p.val ((P:ℝ)*x)/(2*Real.pi*L) := by
    have h₁ := hCoeff (Shell.actual ω r 0 G)
    have h₂ := hCoeff (Shell.actual ω r 0 G₀)
    have h₃ := hCoeff (column ω r 0 0 H)
    unfold R
    rw [map_sub,map_sub,Jet.eval_sub (h₁.sub h₂).1 h₃ le_rfl,
      Jet.eval_sub h₁ h₂ le_rfl,Complex.sub_re,Complex.sub_re,hFlat,
      eval_phase_displacement hP L p hdeg x]
    unfold Shell.realLift axis
    ring
  have hNorm : |(eval (Jet.unpack 0 R) x).re| ≤ ‖R‖ := by
    rw [displacement_norm_zero]
    exact (Complex.abs_re_le_norm _).trans ((hCoeff R).eval_bound (by simp))
  have hS : Shell.realLift (axis ω r 0 G) x-preliminaryLift a ε D x-
      p.val ((P:ℝ)*x)/(2*Real.pi*L) = (eval (Jet.unpack 0 R) x).re+
        (Shell.realLift (axis ω r 0 G₀) x-preliminaryLift a ε D x) := by rw [he]; ring
  rw [hS]
  exact ((abs_add_le _ _).trans (add_le_add (hNorm.trans hI') (hInit x))).trans_eq (by ring)

end KAM.III.Profile
