import KAM.I.ShellTheorem
import KAM.I.JacobiWaveSpec
import KAM.I.FitHol

/-! Single-valued response in the real weighted coordinate space. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton
open Wiener (X L1)
open Filter Topology

open Classical in
def actual (ω r s : ℝ) (x : X) : X :=
  if h : ∃ y : X, Solution ω 0 (Jet.unpack r x) (Jet.unpack s y) then h.choose else 0

variable {ω τ γ C r s ρ : ℝ} {f v : Strip.Seq} {x : X}

theorem to_real (hs : Wiener.Mem (Wiener.weight s) v)
    (hr : RealSeq v) (hz : v 0 = 0) : ∃ y : X, Jet.unpack s y = v := by
  let y := Wiener.pack (Wiener.weight_pos s) hs
  have hm : y ∈ X := by
    change y 0 = 0 ∧ ∀ k, y (-k) = star (y k)
    constructor
    · change ((Wiener.weight s 0 : ℂ)*v 0) = 0
      rw [hz,mul_zero]
    · intro k
      change ((Wiener.weight s (-k) : ℂ)*v (-k)) = star ((Wiener.weight s k : ℂ)*v k)
      simp [Wiener.weight_neg,hr k]
  exact ⟨⟨y,hm⟩,Wiener.coeff_pack (Wiener.weight_pos s) hs⟩

theorem actual_identify (hw : Irrational ω) (hp : 0 ≤ ρ)
    (h : Solution ω ρ (Jet.unpack r x) v) (hr : RealSeq v)
    (hs : Wiener.Mem (Wiener.weight s) v) :
    Jet.unpack s (actual ω r s x) = v := by
  have h₀ : Solution ω 0 (Jet.unpack r x) v :=
    ⟨h.normalized,(h.mem.restrict hp).1,(h.deriv.restrict hp).1,
      (h.deriv.restrict hp).2.trans h.small,fun w hw => h.exact_eq w (hw.trans hp)⟩
  obtain ⟨y,hy⟩ := to_real hs hr h.normalized
  have he : ∃ y : X, Solution ω 0 (Jet.unpack r x) (Jet.unpack s y) := ⟨y,by rwa [hy]⟩
  rw [actual,dif_pos he]
  have h₁ := he.choose_spec
  have h₂ := (Jet.unpack_real s he.choose).2
  have hu := LiftSolution.unique hw (axis_solution h₀ hr) (axis_increasing h₀).1
    (axis_solution h₁ h₂)
  apply h₁.mem.eval_ext h₀.mem le_rfl le_rfl
  intro t
  rw [← h₂.eval_real t,← hr.eval_real t]
  exact congrArg Complex.ofReal (add_left_cancel (congrFun hu t))

theorem pref_cut (r : ℝ) (x : X) (n : ℕ) :
    Jet.unpack r (Fit.pref n x) = cut n (Jet.unpack r x) := by
  cases n with
  | zero =>
    rw [show Fit.pref 0 x = 0 by rfl,map_zero]
    funext k
    by_cases hk : k = 0
    · simp [cut,hk,(Jet.unpack_real r x).1]
    have hi : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hh : ¬ |(k:ℝ)| ≤ level 0 / 2 := by simp [level];linarith
    simp [cut,hh]
  | succ n =>
    funext k
    change Wiener.coeff (Wiener.weight r) (Wiener.proj (Fit.size n) x) k = _
    rw [Wiener.coeff_proj,cut,level_succ]
    have hh : k.natAbs ≤ Fit.size n ↔ |(k:ℝ)| ≤ level n := by
      rw [← Strip.abs_cast,level,Fit.size]
      exact_mod_cast Iff.rfl
    simp only [hh]
    rfl

theorem charge_eq (r : ℝ) (x : X) (n : ℕ) :
    charge r n (Jet.unpack r x) = Fit.mass x n := by
  rw [Fit.mass,Jet.unpack_norm r,map_sub,pref_cut,pref_cut]
  rfl

theorem real_scalar (r : ℝ) (x : X) (t : ℝ) :
    Jet.unpack r (t • x) = (t:ℂ) • Jet.unpack r x := by
  rw [map_smul]
  funext k
  simp [Complex.real_smul]

end KAM.I.Shell
