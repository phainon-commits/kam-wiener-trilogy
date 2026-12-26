import KAM.I.NewtonExact
import KAM.I.JetFourier

/-! Exact frequency identity and energy bounds for a transported Fourier wave. -/
noncomputable section
namespace KAM.I.Strip
open Filter Topology

def carrier (p : ℤ) (u : Seq) := compose (spike p 1) u

variable {ρ c L B C₂ M : ℝ} {p : ℤ} {u : Seq}

theorem mem_carrier (hu : Mem ρ u) (hr : 0 ≤ ρ) (p : ℤ) :
    Mem ρ (carrier p u) := (compose_bound hu hr (mem_spike _ _ _)).1

theorem eval_carrier (hu : Mem ρ u) (p : ℤ) {z : ℂ} (hz : |z.im| ≤ ρ) :
    eval (carrier p u) z = wave p (Newton.lift u z) := by
  rw [carrier,eval_compose hu (mem_spike _ _ _) hz,eval_spike,one_mul]
  rfl

theorem carrier_identity (hr : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u)) (p i : ℤ) :
    (p:ℂ) * conv (Newton.slope u) (carrier p u) i = (i:ℂ) * carrier p u i := by
  have hf := mem_carrier hu hr.le p
  have ha := Newton.mem_slope hd
  have hg := (ha.product hf hr.le).1
  have hder := (hf.derivative hr).1
  rw [sub_self] at hder
  have he : mode p • conv (Newton.slope u) (carrier p u) = D (carrier p u) := by
    apply (hg.scale (mode p)).1.eval_ext hder hr.le le_rfl
    intro x
    have hx : |(x:ℂ).im| < ρ := by simpa using hr
    have h₁ := (Newton.deriv_lift hu hd hx).const_mul (mode p)
    have h₂ := h₁.cexp
    have ht : eval (carrier p u) =ᶠ[𝓝 (x:ℂ)]
        (fun z => Complex.exp (mode p * Newton.lift u z)) := by
      have ho : IsOpen {z : ℂ | |z.im| < ρ} := isOpen_lt Complex.continuous_im.abs continuous_const
      filter_upwards [ho.mem_nhds hx] with z hz
      exact eval_carrier hu p (le_of_lt hz)
    rw [eval_scale,ha.eval_conv hf hx.le,eval_carrier hu p hx.le,
      (hf.hasDeriv hx).unique (h₂.congr_of_eventuallyEq ht)]
    unfold wave
    ring
  have hh := congrFun he i
  simp only [Pi.smul_apply,smul_eq_mul,D,Coeff.diagonal_apply,mode,Complex.ofReal_mul,
    Complex.ofReal_intCast] at hh
  apply mul_left_cancel₀ (show (↑(2:ℝ):ℂ) * Real.pi * Complex.I ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero)) Complex.I_ne_zero)
  linear_combination hh

theorem carrier_energy (hr : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u))
    (hs : size ρ (D u) ≤ 1/16) (hb : size ρ (D u) ≤ B)
    (he : ∀ z : ℂ, |z.im| < ρ → ‖wave p (Newton.lift u z)‖ ≤ M) :
    let f := carrier p u
    let g := conv (Newton.slope u) f
    Mem ρ f ∧ Mem ρ g ∧ Energy ρ f M ∧ Energy ρ (g-f) (B*M) ∧
      Energy ρ g (2*M) ∧ ∀ i : ℤ, (p:ℂ) * g i = (i:ℂ) * f i := by
  intro f g
  have ha := Newton.mem_slope hd
  have hf : Mem ρ f := mem_carrier hu hr.le p
  have hg : Mem ρ g := (ha.product hf hr.le).1
  have hx (z : ℂ) (hz : |z.im| < ρ) : ‖eval f z‖ ≤ M :=
    (congrArg norm (eval_carrier hu p hz.le)).trans_le (he z hz)
  refine ⟨hf,hg,energy_open hr (fun _ _ h => (hf.restrict h.le).1) hx,
    energy_open hr (fun _ _ h => ((hg.sub hf).1.restrict h.le).1) ?_,
    energy_open hr (fun _ _ h => (hg.restrict h.le).1) ?_,carrier_identity hr hu hd p⟩
  · intro z hz
    rw [hg.eval_sub hf hz.le,ha.eval_conv hf hz.le,Newton.eval_slope hd hz.le,
      add_mul,one_mul,add_sub_cancel_left,norm_mul]
    exact mul_le_mul ((hd.eval_bound hz.le).trans hb) (hx z hz) (norm_nonneg _)
      ((size_nonneg _ _).trans hb)
  · intro z hz
    have hh := ((unit_mem ρ).add hd).2
    rw [unit_size] at hh
    rw [ha.eval_conv hf hz.le,norm_mul]
    exact mul_le_mul ((ha.eval_bound hz.le).trans (hh.trans (by linarith)))
      (hx z hz) (norm_nonneg _) (by norm_num)

theorem carrier_physical (hL : 0 < L) (hc : 0 < c) (hp : |(p:ℝ)| ≤ L)
    (hu : Mem (c/L) u) (hd : Mem (c/L) (D u))
    (hs : size (c/L) (D u) ≤ 1/16) (hb : size (c/L) (D u) ≤ B)
    (he : ∀ z : ℂ, |z.im| < c/L → ‖wave p (eval u z)‖ ≤ C₂) :
    let f := carrier p u
    let g := conv (Newton.slope u) f
    let M := Real.exp (2*Real.pi*c)*C₂
    Mem (c/L) f ∧ Mem (c/L) g ∧ Energy (c/L) f M ∧ Energy (c/L) (g-f) (B*M) ∧
      Energy (c/L) g (2*M) ∧ ∀ i : ℤ, (p:ℂ) * g i = (i:ℂ) * f i := by
  apply carrier_energy (div_pos hc hL) hu hd hs hb
  intro z hz
  rw [Newton.lift,wave_translate,norm_mul]
  refine mul_le_mul ((wave_norm hz.le p).trans ?_) (he z hz) (norm_nonneg _) (by positivity)
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*Real.pi*(c/L))).trans_eq ?_
  field_simp

end KAM.I.Strip
