import KAM.II.PacketCenter
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace KAM.II.Packet
open I.Strip MeasureTheory Set

def packetFourier (ψ : ℝ → ℝ) (j : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, waveR (ψ x) * wave (-j) x

theorem centered_continuous (l : ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ) (j : ℤ) :
    Continuous (fun x => centeredRow l ψ x j) := by
  unfold centeredRow
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun z : ℝ × ℝ => (window l z.2 : ℂ) *
    (waveR (ψ (z.1+z.2)) * wave (-j) (z.1+z.2 : ℝ)))
  unfold waveR window
  exact (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun z : ℝ × ℝ => ((1-(z.2/l)^2)^2 : ℝ))).mul
    (((wave_continuous 1).comp (hψ.comp (continuous_fst.add continuous_snd))).mul
      ((wave_continuous (-j)).comp (continuous_fst.add continuous_snd)))

theorem centered_average (l : ℝ) (hl : 0 < l) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hper : Function.Periodic (fun x => waveR (ψ x)) 1) (j : ℤ) :
    (∫ x in (0:ℝ)..1, centeredRow l ψ x j) = (16*l/15 : ℝ) • packetFourier ψ j := by
  let G : ℝ → ℂ := fun x => waveR (ψ x) * wave (-j) x
  have hG : Continuous G := ((wave_continuous 1).comp hψ).mul (wave_continuous (-j))
  have hp : Function.Periodic G 1 := by
    intro x
    unfold G
    rw [show waveR (ψ (x+1)) = waveR (ψ x) from hper x, Complex.ofReal_add, Complex.ofReal_one, wave_period_lag]
  let F : ℝ → ℝ → ℂ := fun x y => window l y • G (x+y)
  have hF : Continuous F.uncurry := by
    change Continuous fun z : ℝ × ℝ => window l z.2 • G (z.1+z.2)
    have hw : Continuous (window l) := by unfold window; fun_prop
    exact (hw.comp continuous_snd).smul (hG.comp (continuous_fst.add continuous_snd))
  have hint : IntegrableOn F.uncurry (uIoc 0 1 ×ˢ uIoc (-l) l) := by
    apply (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    rw [uIoc_of_le zero_le_one, uIoc_of_le (by linarith : -l ≤ l)]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  change (∫ x in (0:ℝ)..1, ∫ y in -l..l, (window l y : ℂ)*G (x+y)) = _
  simp only [← Complex.real_smul]
  change (∫ x in (0:ℝ)..1, ∫ y in -l..l, F x y) = _
  rw [intervalIntegral_intervalIntegral_swap hint]
  have hrow (y : ℝ) : (∫ x in (0:ℝ)..1, F x y) = window l y • packetFourier ψ j := by
    unfold F
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_add_right, zero_add,
      add_comm 1 y]
    change window l y • (∫ x in y..y+1, G x) = window l y • (∫ x in (0:ℝ)..1, G x)
    rw [show (∫ x in y..y+1, G x) = ∫ x in (0:ℝ)..1, G x by simpa only [zero_add] using hp.intervalIntegral_add_eq y 0]
  simp_rw [hrow]
  rw [intervalIntegral.integral_smul_const, window_integral l hl]

theorem centered_sum (l : ℝ) (hl : 0 < l) (M : ℕ) (hM : 0 < M) (b : ℤ)
    (K : ℝ) (hK : 0 ≤ K) (hMl : (M:ℝ)*l ≤ 1) (hKl : K*l^2 ≤ 1)
    (ψ d dd : ℝ → ℝ) (hp : ∀ y, HasDerivAt ψ (d y) y)
    (hd : ∀ y, HasDerivAt d (dd y) y) (hdd : Continuous dd)
    (hcurv : ∀ y, |dd y| ≤ K) (x : ℝ) (S : Finset ℤ) :
    ∑ n ∈ S, ‖centeredRow l ψ x (b+(M:ℤ)*n)‖ ≤ 3*packetConst/(M:ℝ) := by
  let m := nearest M b (d x)
  let j₀ := b+(M:ℤ)*m
  let p : ℝ → ℝ := fun y => ψ (x+y) - (j₀:ℝ)*(x+y)
  let q : ℝ → ℝ := fun y => d (x+y) - (j₀:ℝ)
  let r : ℝ → ℝ := fun y => dd (x+y)
  have hp' (y : ℝ) : HasDerivAt p (q y) y := by
    have ht := (hasDerivAt_const y x).add (hasDerivAt_id y)
    simpa only [p, q, Function.comp_apply, zero_add, one_mul, mul_one] using! ((hp (x+y)).comp y ht).sub (ht.const_mul (j₀:ℝ))
  have hd' (y : ℝ) : HasDerivAt q (r y) y := by
    have ht := (hasDerivAt_const y x).add (hasDerivAt_id y)
    simpa [q, r, Function.comp_def] using ((hd (x+y)).comp y ht).sub_const (j₀:ℝ)
  have hc : Continuous r := hdd.comp (continuous_const.add continuous_id)
  have hcurv' (y : ℝ) (_ : |y| ≤ l) : |r y| ≤ 1/l^2 :=
    (hcurv (x+y)).trans ((le_div_iff₀ (sq_pos_of_pos hl)).2 hKl)
  have hq (y : ℝ) (hy : |y| ≤ l) : |q y| ≤ 2/l := by
    have ht := derivative_variation d dd hd K hcurv x y
    have hj := nearest_err M hM b (d x)
    have hM' : (M:ℝ) ≤ 1/l := (le_div_iff₀ hl).2 hMl
    have hK' : K*l ≤ 1/l := (le_div_iff₀ hl).2 (by rw [mul_assoc, ← pow_two]; exact hKl)
    calc
      _ = |(d (x+y)-d x)+(d x-(j₀:ℝ))| := by unfold q; congr 1; ring
      _ ≤ |d (x+y)-d x|+|d x-(j₀:ℝ)| := abs_add_le _ _
      _ ≤ K*|y|+(M:ℝ)/2 := add_le_add ht hj
      _ ≤ K*l+(M:ℝ)/2 := by gcongr
      _ ≤ _ := by rw [show 2/l=2*(1/l) by ring]; linarith [one_div_pos.mpr hl]
  let a := (M:ℝ)*l
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr hM) hl
  obtain ⟨hs, hsum⟩ := weight_summable a ha hMl
  let e : ℤ ≃ ℤ := Equiv.addRight (-m)
  have hb (n : ℤ) : ‖centeredRow l ψ x (b+(M:ℤ)*n)‖ ≤
      packetConst*l*weight a (e n) := by
    have hi : b+(M:ℤ)*n = j₀+(M:ℤ)*(e n) := by
      change b+(M:ℤ)*n = (b+(M:ℤ)*m)+(M:ℤ)*(n + -m)
      ring
    rw [hi, centered_modulate, norm_mul, wave_real, one_mul]
    exact local_weight_bound l hl M (e n) p q r hp' hd' hc hq hcurv'
  calc
    _ ≤ ∑ n ∈ S, packetConst*l*weight a (e n) := Finset.sum_le_sum fun n _ => hb n
    _ = packetConst*l * (∑ n ∈ S, weight a (e n)) := by rw [Finset.mul_sum]
    _ ≤ packetConst*l * (3/a) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg packetConst_pos.le hl.le)
      rw [← e.tsum_eq (weight a)] at hsum
      exact ((e.summable_iff.mpr hs).sum_le_tsum S (fun n _ => weight_nonneg a (e n))).trans hsum
    _ = _ := by
      have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
      unfold a
      field_simp [hl.ne',hM'.ne']


end KAM.II.Packet




