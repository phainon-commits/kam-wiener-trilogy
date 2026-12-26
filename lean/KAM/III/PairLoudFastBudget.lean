import KAM.III.PairLoudFastRawBudget

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Set Filter Finset
open scoped Topology

theorem periodize_iterated {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hleft : ∀ x ≤ ε, f x=0) (hright : ∀ x ≥ 1-ε, f x=0) (j : ℕ) (x : ℝ) :
    iteratedFDeriv ℝ j (periodize f) x = iteratedFDeriv ℝ j f (Int.fract x) := by
  let k := ⌊x⌋
  have hk : (k:ℝ) ≤ x ∧ x < (k:ℝ)+1 := Int.floor_eq_iff.mp rfl
  rcases hk.1.eq_or_lt with he | hi
  · have hx : Int.fract x=0 := by
      unfold Int.fract
      exact sub_eq_zero.mpr he.symm
    have h₀ : f =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds hε] with y hy
      exact hleft y hy.le
    have h₁ : periodize f =ᶠ[𝓝 x] (fun _ => 0) := by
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
    rw [hx,(h₀.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds,(h₁.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    cases j <;> simp
  · have hloc : periodize f =ᶠ[𝓝 x] (fun y => f (y+(-(k:ℝ)))) := by
      filter_upwards [Ioo_mem_nhds hi hk.2] with y hy
      unfold periodize Int.fract
      rw [Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩,sub_eq_add_neg]
    rw [(hloc.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds,iteratedFDeriv_comp_add_right]
    rfl

theorem fastChart_uniform_budget (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ratio b U : ℝ}, 0 < ratio → ratio < 1 → 0 < b → 0 < U →
      b/(U*ratio) ≤ 1/8 → IteratedBudget n (B*(b/(U*ratio))) (fastChart ratio b U) := by
  let g := interior (0.1:ℝ) 0.2 0.75 0.9
  let A : ℝ → ℝ := fun s => ∑ j ∈ range (n+1), ‖iteratedFDeriv ℝ j g s‖
  have hg : ContDiff ℝ n g := interior_contDiff ..
  have hA : Continuous A := continuous_finsetSum _ fun j hj =>
    (hg.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj))).norm
  obtain ⟨G,hG⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨C,hC,hr⟩ := fastDerivative_uniform_local n
  let B := 1+binomBudget n*max 0 G*C
  have hB : 0 < B := by dsimp [B]; positivity [binomBudget_nonneg n]
  refine ⟨B,hB,?_⟩
  intro ratio b U hRat hRat₁ hb hU hη
  let η := b/(U*ratio)
  let f := fastDisplacement ratio b U
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hf : ContDiff ℝ n f := fastDisplacement_contDiff hRat hRat₁
  have hzero₀ (x : ℝ) (hx : x ≤ 0.1) : g x*f x=0 := by
    rw [show g x=0 from interior_zero (by norm_num) (by norm_num) (.inl hx),zero_mul]
  have hzero₁ (x : ℝ) (hx : 1-0.1 ≤ x) : g x*f x=0 := by
    rw [show g x=0 from interior_zero (by norm_num) (by norm_num) (.inr (by linarith)),zero_mul]
  refine ⟨fastChart_contDiff hRat hRat₁,fun j hj x => ?_⟩
  change ‖iteratedFDeriv ℝ j (periodize (fun x => g x*f x)) x‖ ≤ B*η
  rw [periodize_iterated (by norm_num) (by norm_num) hzero₀ hzero₁]
  let s := Int.fract x
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  have hGa (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i g s‖ ≤ max 0 G := calc
    _ ≤ A s := single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi))
    _ = ‖A s‖ := (Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)).symm
    _ ≤ G := hG s hs
    _ ≤ _ := le_max_right _ _
  change ‖iteratedFDeriv ℝ j (g*f) s‖ ≤ B*η
  refine (norm_iteratedFDeriv_mul_le hg hf s (by exact_mod_cast hj)).trans ?_
  calc
    _ ≤ ∑ i ∈ range (j+1), (j.choose i:ℝ)*max 0 G*(C*η) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hGa i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj)) (by positivity))
        (hr hRat hRat₁ hb hU hη (j-i) ((Nat.sub_le _ _).trans hj) s hs)
        (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ range (j+1), (j.choose i:ℝ))*max 0 G*(C*η) := by rw [sum_mul,sum_mul]
    _ ≤ binomBudget n*max 0 G*(C*η) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (single_le_sum
        (f:=fun j => ∑ i ∈ range (j+1), (j.choose i:ℝ)) (fun _ _ => by positivity)
        (mem_range.mpr (Nat.lt_succ_of_le hj))) (le_max_left _ _)) (by positivity)
    _ ≤ B*η := by dsimp [B]; nlinarith only [hη₀]

end KAM.III.History.LoudPhase
