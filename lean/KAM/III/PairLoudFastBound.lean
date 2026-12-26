import KAM.III.PairLoudFastExtension

noncomputable section
namespace KAM.III.History.LoudPhase
open Set Filter
open scoped Topology

theorem deriv_periodize {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hleft : ∀ x ≤ ε, f x=0)
    (hright : ∀ x ≥ 1-ε, f x=0) (x : ℝ) :
    HasDerivAt (periodize f) (f' (Int.fract x)) x := by
  let k := ⌊x⌋
  have hk : (k:ℝ) ≤ x ∧ x < (k:ℝ)+1 := Int.floor_eq_iff.mp rfl
  rcases hk.1.eq_or_lt with he | hi
  · have hx : Int.fract x=0 := by
      unfold Int.fract
      exact sub_eq_zero.mpr he.symm
    have h₀ : HasDerivAt f 0 0 := (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hε] with y hy
      exact hleft y hy.le)
    rw [hx,(hd 0).unique h₀]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show (k:ℝ)-ε<x by linarith) (show x<(k:ℝ)+ε by linarith)] with y hy
    have hya : (k:ℝ)-ε < y := hy.1
    have hyb : y < (k:ℝ)+ε := hy.2
    change f (Int.fract y)=0
    by_cases hh : (k:ℝ) ≤ y
    · have hky : ⌊y⌋=k := Int.floor_eq_iff.mpr ⟨hh,by linarith⟩
      apply hleft
      rw [Int.fract,hky]
      linarith
    · have hky : ⌊y⌋=k-1 := Int.floor_eq_iff.mpr (by
        push_cast
        constructor <;> linarith [lt_of_not_ge hh])
      apply hright
      rw [Int.fract,hky]
      push_cast
      linarith
  · have hg := (hd (x-(k:ℝ))).comp x ((hasDerivAt_id x).sub_const (k:ℝ))
    simp only [mul_one] at hg
    apply hg.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hi hk.2] with y hy
    change f (Int.fract y) = f (y-(k:ℝ))
    rw [Int.fract,Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩]

theorem fastMask_derivative_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, |deriv (interior 0.1 0.2 0.75 0.9) x| ≤ C := by
  have hG := (interior_contDiff (n:=1) 0.1 0.2 0.75 0.9)
  have hC := (contDiff_one_iff_deriv.mp hG).2
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hC.continuousOn
  exact ⟨max 0 C,le_max_left _ _,fun x hx => (by simpa only [Real.norm_eq_abs] using hC x hx :
    |deriv (interior 0.1 0.2 0.75 0.9) x| ≤ C).trans (le_max_right _ _)⟩

theorem fastChart_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ratio b U : ℝ}, 0 < ratio → ratio < 1 → 0 < b → 0 < U →
      b/(U*ratio) ≤ 1 → ∀ x, |deriv (fastChart ratio b U) x| ≤ C*(b/(U*ratio)) := by
  obtain ⟨C,hC,hCd⟩ := fastMask_derivative_bound
  refine ⟨2*(C+1),by positivity,?_⟩
  intro ratio b U hRat hRat₁ hb hU ht x
  let f := interior (0.1:ℝ) 0.2 0.75 0.9
  let q := fastDisplacement ratio b U
  let d (s : ℝ) := (1-ratio)*(Real.exp ((b/(U*ratio))*s)-1)/fastArg ratio b U (s/U)
  let f' (s : ℝ) := deriv f s*q s+f s*d s
  have hS (s : ℝ) : HasDerivAt f (deriv f s) s :=
    ((interior_contDiff (n:=1) ..).differentiable (by norm_num) s).hasDerivAt
  have hd (s : ℝ) : HasDerivAt (fun y => f y*q y) (f' s) s :=
    (hS s).mul (fastDisplacement_deriv hRat hRat₁ hb hU)
  have hzL (s : ℝ) (hs : s ≤ 0.1) : f s*q s=0 := by
    rw [show f s=0 from interior_zero (by norm_num) (by norm_num) (.inl hs),zero_mul]
  have hzR (s : ℝ) (hs : 1-0.1 ≤ s) : f s*q s=0 := by
    rw [show f s=0 from interior_zero (by norm_num) (by norm_num) (.inr (by linarith)),zero_mul]
  have hDx : deriv (fastChart ratio b U) x=f' (Int.fract x) :=
    (deriv_periodize hd (by norm_num) (by norm_num) hzL hzR x).deriv
  let s := Int.fract x
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have h₁ := hCd s hs
  have h₂ := fastDisplacement_bound hRat hRat₁ hb hU ht hs
  have h₃ := interior_bounds 0.1 0.2 0.75 0.9 s
  have h₄ := fastDisplacement_deriv_bound hRat hRat₁ hb hU ht hs
  rw [hDx]
  change |deriv f s*q s+f s*d s| ≤ _
  calc
    _ ≤ |deriv f s| * |q s|+|f s| * |d s| := by simpa only [abs_mul] using abs_add_le (deriv f s*q s) (f s*d s)
    _ ≤ C*(2*(b/(U*ratio)))+1*(2*(b/(U*ratio))) := by
      rw [abs_of_nonneg h₃.1]
      exact add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) hC) (mul_le_mul h₃.2 h₄ (abs_nonneg _) zero_le_one)
    _ = _ := by ring

end KAM.III.History.LoudPhase
