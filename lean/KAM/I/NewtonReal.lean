import KAM.I.JetInverse
import KAM.I.NewtonStep

/-! Real symmetry for the actual updates, including their complex recentering rule. -/
namespace KAM.I.Strip
open scoped ComplexConjugate

variable {ρ R : ℝ} {f g b w : Seq}

theorem RealSeq.plus (hf : RealSeq f) (hg : RealSeq g) : RealSeq (f+g) :=
  fun k => by simp [hf k, hg k]

theorem RealSeq.minus (hf : RealSeq f) (hg : RealSeq g) : RealSeq (f-g) :=
  fun k => by simp [hf k, hg k]

theorem RealSeq.opposite (hf : RealSeq f) : RealSeq (-f) :=
  fun k => by simp [hf k]

theorem RealSeq.mean_real (hf : RealSeq f) : conj (f 0) = f 0 := by
  simpa using (hf 0).symm

theorem mode_flip (i : ℤ) : mode (-i) = conj (mode i) := by simp [mode, map_ofNat]

theorem wave_flip (i : ℤ) {x : ℂ} (hx : conj x = x) : wave (-i) x = conj (wave i x) := by
  rw [wave, wave, ← Complex.exp_conj, map_mul, hx, mode_flip]

theorem RealSeq.differentiated (hf : RealSeq f) : RealSeq (D f) := by
  intro i
  simp [D, Coeff.diagonal_apply, hf i,mode_flip]

theorem RealSeq.translated (hf : RealSeq f) (ω : ℝ) : RealSeq (translate ω f) := by
  intro i
  simp [translate,hf i,wave_flip i (Complex.conj_ofReal ω)]

theorem RealSeq.solved_plus (hf : RealSeq f) (ω : ℝ) : RealSeq (solvePlus ω f) := by
  intro i
  simp [solvePlus, Coeff.invertOffZero, Coeff.diagonal_apply, symbol,
    wave_flip i (Complex.conj_ofReal ω), hf i, apply_ite]
  split <;> simp_all

theorem RealSeq.solved_minus (hf : RealSeq f) (ω : ℝ) : RealSeq (solveMinus ω f) :=
  (hf.solved_plus (-ω)).opposite

theorem RealSeq.times (hf : RealSeq f) (hg : RealSeq g) : RealSeq (conv f g) := by
  intro i
  unfold conv
  rw [Complex.conj_tsum,← (Equiv.neg ℤ).tsum_eq (fun j => f j * g (-i-j))]
  apply tsum_congr
  intro j
  change f (-j) * g (-i - -j) = _
  rw [show -i - -j = -(i-j) by omega,hf j,hg (i-j),map_mul]

theorem RealSeq.adjust (hb : RealSeq b) (hf : RealSeq f) : RealSeq (adjusted b f) := by
  apply (hb.times hf).plus
  intro i
  simp [hb i,hb.mean_real,(hb.times hf).mean_real]

theorem unit_real : RealSeq unit := by
  intro i
  simp [unit,spike, apply_ite]

theorem RealSeq.inverted (hf : RealSeq f) (hp : 0 ≤ ρ)
    (hm : Mem ρ f) (hb : Mem ρ b) (hi : conv f b = unit) : RealSeq b := by
  apply hb.real_of_eval hp
  intro x
  have hx : |(x:ℂ).im| ≤ ρ := by simpa using hp
  have h := (hm.eval_conv hb hx).symm
  rw [hi,eval_unit] at h
  have hr := hf.eval_conj (x:ℂ)
  rw [Complex.conj_ofReal] at hr
  have he := congrArg conj h
  rw [map_mul, ← hr,map_one] at he
  have hh := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (he.trans h.symm)
  obtain ⟨a,ha⟩ := Complex.conj_eq_iff_real.mp hh
  rw [ha,Complex.ofReal_re]

theorem RealSeq.composed (hf : RealSeq f) (hg : RealSeq g) (hp : 0 ≤ ρ)
    (hm : Mem ρ g) (hb : Mem (ρ+size ρ g) f) : RealSeq (compose f g) := by
  apply (compose_bound hm hp hb).1.real_of_eval hp
  intro x
  rw [eval_compose hm hb (z := x) (by simpa using hp), ← hg.eval_real x,
    ← Complex.ofReal_add]
  exact hf.eval_real _

theorem inverse_real_fixed (hp : 0 ≤ ρ) (hw : Mem (ρ+R) w)
    (hw' : Mem (ρ+R) (D w)) (hb : size (ρ+R) w ≤ R)
    (hd : size (ρ+R) (D w) ≤ 1/2) (hr : RealSeq w)
    (hg : Mem ρ g) (hsg : size ρ g ≤ R) (he : compose w g = g) : RealSeq g := by
  obtain ⟨v,hv,hb',hr',hx⟩ := inverse_real hp hw hw' hb hd hr
  have hv' : compose w v = v := by
    apply (compose_on_ball hp hw hv hb').1.eval_ext hv hp hp
    intro x
    rw [eval_compose hv (hw.restrict (add_le_add_right hb' ρ)).1 (by simpa using hp)]
    linear_combination -(hx x)
  have h := compose_diff hv hg hp hb' hsg hw hw'
  rw [he,hv'] at h
  have h0 := h.trans (mul_le_mul_of_nonneg_right hd (size_nonneg _ _))
  rwa [← sub_eq_zero.mp ((hv.sub hg).1.size_eq_zero (by linarith))]

end KAM.I.Strip
