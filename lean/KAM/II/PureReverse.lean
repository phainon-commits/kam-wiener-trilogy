import KAM.II.PureInverse

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton MeasureTheory
open scoped ComplexConjugate

theorem scaledLift_succ (q : ℕ) (u : Seq) (hq : 0 < q) (x : ℝ) :
    scaledLift q u (x+1) = scaledLift q u x+1 := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hp (z : ℂ) (n : ℕ) : eval u (z+(n:ℂ)) = eval u z := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← add_assoc, eval_periodic,ih]
  unfold scaledLift Shell.realLift
  rw [mul_add,mul_one,Complex.ofReal_add,Complex.ofReal_natCast,hp]
  field_simp [hq']
  ring

theorem scaledInverse {q : ℕ} (hq : 0 < q) {u v : Seq}
    (h : Function.RightInverse (Shell.realLift v) (Shell.realLift u)) :
    Function.RightInverse (scaledLift q v) (scaledLift q u) := by
  intro x
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold scaledLift
  rw [show (q:ℝ)*(Shell.realLift v ((q:ℝ)*x)/(q:ℝ)) = Shell.realLift v ((q:ℝ)*x) by
    field_simp [hq'], h]
  field_simp [hq']

theorem reverse_pullback {F U : Seq} {ω : ℝ} (hU : Solution ω 0 F U) (hUR : RealSeq U)
    (g : ℝ → ℝ) (hg : Continuous g) (hg₁ : ∀ x, g (x+1) = g x+1)
    (hg₂ : Function.LeftInverse g (Shell.realLift U)) (L i : ℤ) :
    (∫ x in (0:ℝ)..1, (1+(eval (D U) x).re) •
      (wave L (Shell.realLift U x : ℂ) * wave (-i) x)) =
      ∫ y in (0:ℝ)..1, wave L y * wave (-i) (g y : ℂ) := by
  let H := Shell.realLift U
  let G : ℝ → ℂ := fun y => wave L y * wave (-i) (g y:ℂ)
  have hG : Continuous G := (wave_continuous L).mul ((wave_continuous (-i)).comp hg)
  have hGp : Function.Periodic G 1 := by
    intro y
    unfold G
    rw [hg₁,Complex.ofReal_add,Complex.ofReal_one,wave_period_lag,
      Complex.ofReal_add,Complex.ofReal_one,wave_period_lag]
  have hDc : Continuous (fun x : ℝ => 1+(eval (D U) x).re) :=
    continuous_const.add (Complex.continuous_re.comp (hU.deriv.continuous_eval le_rfl))
  have hv := intervalIntegral.integral_deriv_smul_comp
    (a := (0:ℝ)) (b := 1) (fun x _ => Shell.axis_lift_deriv hU x) hDc.continuousOn hG
  have h₁ : H 1 = H 0+1 := by
    simpa only [H,zero_add] using (Shell.axis_solution hU hUR).degree 0
  rw [show Shell.realLift U 1 = Shell.realLift U 0+1 from h₁] at hv
  have hgv (x : ℝ) : g (Shell.realLift U x) = x := hg₂ x
  simp only [Function.comp_apply,G,hgv] at hv
  exact hv.trans (by simpa only [zero_add] using hGp.intervalIntegral_add_eq (H 0) 0)

theorem reverse_row {q : ℕ} (hq : 0 < q) {U u v F : Seq} {ω ρ : ℝ}
    (hρ : 0 < ρ) (hU : Solution ω ρ F U) (hUR : RealSeq U)
    (he : Shell.realLift U = scaledLift q u)
    (hv : Mem (1/8) v) (hInv : Function.RightInverse (Shell.realLift v) (Shell.realLift u))
    (L i : ℤ) :
    (L:ℂ) * (if (q:ℤ) ∣ i-L then Packet.packetFourier
      (displacementPhase v (-(i:ℝ)/(q:ℝ))) ((i-L)/(q:ℤ)) else 0) =
      (i:ℂ) * carrier L U i := by
  let G := scaledLift q v
  have hZ := shrink_solution hU hρ.le
  have hR : Function.RightInverse G (Shell.realLift U) := by
    rw [he]
    exact scaledInverse hq hInv
  have hL : Function.LeftInverse G (Shell.realLift U) :=
    fun x => (Shell.axis_increasing hZ).1.injective (hR (Shell.realLift U x))
  have hcG : Continuous G := by
    unfold G scaledLift Shell.realLift
    exact (continuous_id.add (Complex.continuous_re.comp (hv.continuous_eval (by norm_num)))).comp
      (continuous_const.mul continuous_id) |>.div_const _
  have hrow := reverse_pullback hZ hUR G hcG (scaledLift_succ q v hq) hL L i
  have hF := mem_carrier hU.mem hρ.le L
  have hS := mem_slope hU.deriv
  have hC := (hS.product hF hρ.le).1
  have hh := hC.fourier hρ.le i
  have hEq (x : ℝ) : eval (conv (Newton.slope U) (carrier L U)) x * conj (wave i x) =
      (1+(eval (D U) x).re) •
        (wave L (Shell.realLift U x : ℂ) * wave (-i) x) := by
    have hx : |(x:ℂ).im| ≤ ρ := by simpa using hρ.le
    rw [hS.eval_conv hF hx,eval_slope hU.deriv hx,eval_carrier hU.mem L hx,
      ← Shell.axis_embedding hUR,← wave_flip i (Complex.conj_ofReal x),
      Complex.real_smul,Complex.ofReal_add,Complex.ofReal_one,
      (hUR.differentiated).eval_real,mul_assoc]
  simp_rw [hEq] at hh
  rw [hh] at hrow
  rw [← carrier_identity hρ hU.mem hU.deriv]
  congr 1
  rw [hrow]
  let ψ := displacementPhase v (-(i:ℝ)/(q:ℝ))
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hE (y : ℝ) : wave L y * wave (-i) (G y : ℂ) =
      Packet.waveR (ψ ((q:ℝ)*y))*wave (-(i-L)) y := by
    rw [← Packet.waveR_cast_mul,← Packet.waveR_cast_mul,← Packet.waveR_cast_mul,
      ← Packet.waveR_add,← Packet.waveR_add]
    congr 1
    unfold G scaledLift Shell.realLift ψ displacementPhase
    push_cast
    field_simp [hq'.ne']
    ring
  simp_rw [hE]
  have hpc : Continuous ψ :=
    continuous_const.mul (Complex.continuous_re.comp (hv.continuous_eval (by norm_num)))
  exact (compressed_row q hq _ ((wave_continuous 1).comp hpc)
    (fun x => congrArg Packet.waveR (displacement_periodic v (-(i:ℝ)/(q:ℝ)) x)) _).symm

end KAM.II.Pure

