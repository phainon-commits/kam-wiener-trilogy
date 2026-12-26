import KAM.III.PairLoudShapesConcrete

noncomputable section
namespace KAM.III.History.LoudPhase
open Set Filter
open scoped Topology

def fastDisplacement (ratio b U s : ℝ) : ℝ := U * ψ ratio b U (s/U)-s

theorem fastDisplacement_zero {ratio b U : ℝ} : fastDisplacement ratio b U 0 = 0 := by
  simp [fastDisplacement,ψ,fastArg]

theorem fastDisplacement_deriv {ratio b U s : ℝ} (hRat : 0 < ratio) (hRat₁ : ratio < 1)
    (hb : 0 < b) (hU : 0 < U) :
    HasDerivAt (fastDisplacement ratio b U)
      ((1-ratio)*(Real.exp ((b/(U*ratio))*s)-1)/fastArg ratio b U (s/U)) s := by
  have hd := (fast_deriv (U:=U) (u:=s/U) hRat hRat₁ hb.ne').comp s
    ((hasDerivAt_id s).div_const U)
  have hh := (hd.const_mul U).sub (hasDerivAt_id s)
  have he : b/ratio*(s/U) = b/(U*ratio)*s := by field_simp
  have hg := (fast_pos (b:=b) (U:=U) (u:=s/U) hRat hRat₁).ne'
  have H : HasDerivAt (fastDisplacement ratio b U)
      (U*(Real.exp (b/ratio*(s/U))/fastArg ratio b U (s/U)*(1/U))-1) s := by
    simpa only [fastDisplacement,Function.comp_apply,id_eq] using! hh
  have hEq : U*(Real.exp (b/ratio*(s/U))/fastArg ratio b U (s/U)*(1/U))-1 =
      (1-ratio)*(Real.exp (b/(U*ratio)*s)-1)/fastArg ratio b U (s/U) := by
    let Q := fastArg ratio b U (s/U)
    change U*(Real.exp (b/ratio*(s/U))/Q*(1/U))-1 = _/Q
    rw [show U*(Real.exp (b/ratio*(s/U))/Q*(1/U))=Real.exp (b/ratio*(s/U))/Q by
      field_simp [hU.ne']]
    have hQ : Q ≠ 0 := hg
    rw [div_sub_one hQ]
    congr 1
    dsimp [Q,fastArg]
    rw [he]
    ring
  rwa [hEq] at H

theorem fastDisplacement_deriv_bound {ratio b U s : ℝ} (hRat : 0 < ratio) (hRat₁ : ratio < 1)
    (hb : 0 < b) (hU : 0 < U) (ht : b/(U*ratio) ≤ 1) (hs : s ∈ Icc (0:ℝ) 1) :
    |(1-ratio)*(Real.exp ((b/(U*ratio))*s)-1)/fastArg ratio b U (s/U)| ≤ 2*(b/(U*ratio)) := by
  let t := b/(U*ratio)
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have hts : 0 ≤ t*s := mul_nonneg ht₀ hs.1
  have hts' : t*s ≤ t := mul_le_of_le_one_right ht₀ hs.2
  have he : b/ratio*(s/U)=t*s := by dsimp [t]; field_simp
  have hE : 0 ≤ Real.exp (t*s)-1 := by
    rw [sub_nonneg]
    simpa using Real.exp_monotone hts
  have hq : 1 ≤ fastArg ratio b U (s/U) := by
    unfold fastArg
    rw [he]
    linarith only [mul_nonneg hRat.le hE]
  have hnum : 0 ≤ (1-ratio)*(Real.exp (t*s)-1) := mul_nonneg (sub_nonneg.mpr hRat₁.le) hE
  change |(1-ratio)*(Real.exp (t*s)-1)/_| ≤ 2*t
  rw [abs_of_nonneg (div_nonneg hnum (zero_le_one.trans hq))]
  calc
    _ ≤ (1-ratio)*(Real.exp (t*s)-1) := div_le_self hnum hq
    _ ≤ Real.exp (t*s)-1 := mul_le_of_le_one_left hE (by linarith only [hRat])
    _ ≤ 2*(t*s) := by
      simpa [abs_of_nonneg hts,abs_of_nonneg hE] using Real.abs_exp_sub_one_le
        (show |t*s|≤1 by rw [abs_of_nonneg hts]; exact hts'.trans ht)
    _ ≤ 2*t := by linarith only [hts']

theorem fastDisplacement_bound {ratio b U s : ℝ} (hRat : 0 < ratio) (hRat₁ : ratio < 1)
    (hb : 0 < b) (hU : 0 < U) (ht : b/(U*ratio) ≤ 1) (hs : s ∈ Icc (0:ℝ) 1) :
    |fastDisplacement ratio b U s| ≤ 2*(b/(U*ratio)) := by
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ _ => (fastDisplacement_deriv hRat hRat₁ hb hU).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact fastDisplacement_deriv_bound hRat hRat₁ hb hU ht hy)
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hs
  rw [fastDisplacement_zero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity) hs.2)

end KAM.III.History.LoudPhase
