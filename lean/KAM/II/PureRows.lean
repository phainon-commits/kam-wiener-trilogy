import KAM.II.PureLift

noncomputable section
namespace KAM.II.Pure
open I I.Strip MeasureTheory

theorem wave_scale (q : ℕ) (j : ℤ) (x : ℂ) :
    wave ((q:ℤ)*j) x = wave j ((q:ℂ)*x) := by
  unfold wave mode
  congr 1
  push_cast
  ring

theorem wave_mul_argument (j : ℤ) (x : ℝ) :
    Packet.waveR ((j:ℝ)*x) = wave j x := Packet.waveR_cast_mul j x

theorem wave_fraction_ne_one (q : ℕ) (hq : 0 < q) (j : ℤ) (hj : ¬ (q:ℤ) ∣ j) :
    wave j ((1/(q:ℝ) : ℝ):ℂ) ≠ 1 := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  intro h
  rw [wave,mode,mul_right_comm,← Complex.ofReal_mul] at h
  have he := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re,Complex.one_re] at he
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp he
  apply hj
  refine ⟨k, ?_⟩
  have hr : ((j:ℝ)/(q:ℝ)) = k := by
    apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
    calc
      _ = 2*Real.pi*(j:ℝ)*(1/(q:ℝ)) := by ring
      _ = _ := by simpa only [mul_comm (k:ℝ), mul_assoc] using hk.symm
  exact_mod_cast (div_eq_iff hq'.ne').mp hr |>.trans (mul_comm (k:ℝ) q)

theorem integral_shift {G : ℝ → ℂ} (hG : Function.Periodic G 1) (c : ℝ) :
    (∫ x in (0:ℝ)..1, G (x+c)) = ∫ x in (0:ℝ)..1, G x := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm 1 c]
  simpa only [zero_add] using hG.intervalIntegral_add_eq c 0

theorem integral_scale_periodic {G : ℝ → ℂ} (hc : Continuous G)
    (hG : Function.Periodic G 1) (q : ℕ) (hq : 0 < q) :
    (∫ x in (0:ℝ)..1, G ((q:ℝ)*x)) = ∫ x in (0:ℝ)..1, G x := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [intervalIntegral.integral_comp_mul_left G hq',mul_zero,mul_one]
  have hj := hG.intervalIntegral_add_zsmul_eq (q:ℤ) 0 (fun a b => hc.intervalIntegrable a b)
  rw [zsmul_one, Int.cast_natCast, zero_add] at hj
  rw [hj,← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast,smul_smul,inv_mul_cancel₀ hq',one_smul,zero_add]

theorem compressed_row (q : ℕ) (hq : 0 < q) (F : ℝ → ℂ) (hc : Continuous F)
    (hF : Function.Periodic F 1) (j : ℤ) :
    (∫ x in (0:ℝ)..1, F ((q:ℝ)*x)*wave (-j) x) =
      if (q:ℤ) ∣ j then (∫ y in (0:ℝ)..1, F y*wave (-(j/(q:ℤ))) y) else 0 := by
  have hq₀ : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  by_cases hj : (q:ℤ) ∣ j
  · rw [if_pos hj]
    let k := j / (q:ℤ)
    have hk : (q:ℤ)*k = j := Int.mul_ediv_cancel' hj
    conv_lhs =>
      congr
      ext x
      rw [← hk, ← mul_neg, wave_scale]
    have hper : Function.Periodic (fun y : ℝ => F y * wave (-k) y) 1 := by
      intro y
      change F (y+1)*wave (-k) ((y+1:ℝ):ℂ) = F y*wave (-k) y
      rw [show F (y+1) = F y from hF y, Complex.ofReal_add, Complex.ofReal_one,wave_period_lag]
    simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    exact integral_scale_periodic (hc.mul (wave_continuous (-k))) hper q hq
  · rw [if_neg hj]
    let G : ℝ → ℂ := fun x => F ((q:ℝ)*x)*wave (-j) x
    have hG : Function.Periodic G 1 := by
      intro x
      unfold G
      rw [mul_add,mul_one,Complex.ofReal_add,Complex.ofReal_one,wave_period_lag]
      simpa only [Nat.cast_succ, zero_add, nsmul_eq_mul, mul_one] using
        congrArg (fun a => a * wave (-j) (x:ℂ)) ((hF.nsmul q) ((q:ℝ)*x))
    have ht := integral_shift hG (1/(q:ℝ))
    have hm (x : ℝ) : G (x+1/(q:ℝ)) = wave (-j) ((1/(q:ℝ):ℝ):ℂ) * G x := by
      unfold G
      rw [mul_add,mul_one_div,div_self hq',
        show F ((q:ℝ)*x+1) = F ((q:ℝ)*x) from hF _,Complex.ofReal_add,wave_translate]
      ring
    simp_rw [hm,intervalIntegral.integral_const_mul] at ht
    have hne := wave_fraction_ne_one q hq (-j) (by simpa only [dvd_neg] using hj)
    have hs : (wave (-j) ((1/(q:ℝ):ℝ):ℂ)-1)*(∫ x in (0:ℝ)..1, G x) = 0 := by
      rw [sub_mul,one_mul,ht,sub_self]
    exact (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hne)

end KAM.II.Pure



