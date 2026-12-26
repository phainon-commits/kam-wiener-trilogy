import KAM.III.PairLoudInverse

noncomputable section
namespace KAM.III.History.LoudPhase
open Filter Set
open scoped Topology

def fastChart (ratio b U : ℝ) : ℝ → ℝ :=
  extendChart (fastDisplacement ratio b U) 0.1 0.2 0.75 0.9

theorem fastDisplacement_contDiff {ratio b U : ℝ} (hRat : 0 < ratio) (hRat₁ : ratio < 1)
    {n : ℕ∞} : ContDiff ℝ n (fastDisplacement ratio b U) := by
  have hA : ContDiff ℝ n (fun s : ℝ => fastArg ratio b U (s/U)) := by
    unfold fastArg
    exact contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.div_const U))).sub contDiff_const))
  have h := (hA.log (fun _ => (fast_pos hRat hRat₁).ne')).div_const b
  unfold fastDisplacement ψ
  exact (contDiff_const.mul h).sub contDiff_id

theorem fastChart_contDiff {ratio b U : ℝ} (hRat : 0 < ratio) (hRat₁ : ratio < 1) {n : ℕ∞} :
    ContDiff ℝ n (fastChart ratio b U) :=
  extendChart_contDiff (fastDisplacement_contDiff hRat hRat₁)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem fastChart_exact {ratio b U s : ℝ} (hs : Int.fract s ∈ Icc (0.2:ℝ) 0.75) :
    fastChart ratio b U s = fastDisplacement ratio b U (Int.fract s) :=
  extendChart_eq (by norm_num) (by norm_num) hs

theorem fastChart_uniform {ratio b U : ℝ} (hRat : 0 < ratio) (hRat₁ : ratio < 1)
    (hb : 0 < b) (hU : 0 < U) (ht : b/(U*ratio) ≤ 1) (s : ℝ) :
    |fastChart ratio b U s| ≤ 2*(b/(U*ratio)) := by
  have h := fastDisplacement_bound hRat hRat₁ hb hU ht
    ⟨Int.fract_nonneg s,(Int.fract_lt_one s).le⟩
  have hmask := interior_bounds 0.1 0.2 0.75 0.9 (Int.fract s)
  unfold fastChart extendChart periodize
  rw [abs_mul,abs_of_nonneg hmask.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hmask.2).trans h

theorem fastChart_freeze {ratio b U s : ℝ}
    (hs : Int.fract s ∈ Ioo (0.2:ℝ) 0.75) :
    fastChart ratio b U =ᶠ[𝓝 s] fun y => fastDisplacement ratio b U (y-(⌊s⌋:ℤ)) := by
  let k := (⌊s⌋:ℤ)
  have hL : (k:ℝ)+0.2 < s := by
    have H := hs.1
    unfold Int.fract at H
    dsimp [k]
    linarith only [H]
  have hR : s < (k:ℝ)+0.75 := by
    have H := hs.2
    unfold Int.fract at H
    dsimp [k]
    linarith only [H]
  filter_upwards [Ioo_mem_nhds hL hR] with y hy
  have h₀ : (k:ℝ)+0.2 < y := hy.1
  have h₁ : y < (k:ℝ)+0.75 := hy.2
  have hk : ⌊y⌋=k := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have hF : Int.fract y = y-k := by rw [Int.fract,hk]
  rw [fastChart_exact (by rw [hF]; exact ⟨by linarith,by linarith⟩),hF]

theorem fastChart_deriv_local {ratio b U s : ℝ} (hRat : 0 < ratio) (hRat₁ : ratio < 1)
    (hb : 0 < b) (hU : 0 < U) (hs : Int.fract s ∈ Ioo (0.2:ℝ) 0.75) :
    HasDerivAt (fastChart ratio b U)
      ((1-ratio)*(Real.exp ((b/(U*ratio))*(Int.fract s))-1)/fastArg ratio b U ((Int.fract s)/U)) s := by
  have hh := (fastDisplacement_deriv (s:=s-((⌊s⌋:ℤ):ℝ)) hRat hRat₁ hb hU).comp s
    ((hasDerivAt_id s).sub_const ((⌊s⌋:ℤ):ℝ))
  simp only [Int.fract,id_eq,mul_one] at hh ⊢
  exact hh.congr_of_eventuallyEq (fastChart_freeze hs)

end KAM.III.History.LoudPhase
