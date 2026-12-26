import KAM.III.ProfileSmoothShift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Derivative bounds for the smooth, periodically continued negative-shift ramp. -/
noncomputable section
namespace KAM.III.Profile
open Set Finset Filter KAM.III.History.LoudPhase
open scoped Topology ContDiff

theorem smoothTransition_jet_budget (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m ≤ N, ∀ x : ℝ, |iteratedDeriv m Real.smoothTransition x| ≤ C := by
  let V (x : ℝ) := ∑ j ∈ range (N+1), |iteratedDeriv j Real.smoothTransition x|
  have hs : ContDiff ℝ (N:ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hv : Continuous V := by
    apply continuous_finsetSum
    intro j hj
    exact (hs.continuous_iteratedDeriv j (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj))).abs
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1) hv.continuousOn
  refine ⟨max 1 M,le_max_left _ _,fun m hm x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · have hV : 0 ≤ V x := sum_nonneg fun _ _ => abs_nonneg _
    have hh : V x ≤ M := by simpa only [Real.norm_eq_abs,abs_of_nonneg hV] using hM x hx
    exact (single_le_sum (f:=fun j => |iteratedDeriv j Real.smoothTransition x|)
      (fun j _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hm))).trans
      (hh.trans (le_max_right _ _))
  have hx' : x < 0 ∨ 1 < x := by
    by_cases hh : x < 0
    · exact Or.inl hh
    · exact Or.inr (lt_of_not_ge fun hy => hx ⟨le_of_not_gt hh,hy⟩)
  rcases hx' with hl|hr
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hl] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.iteratedDeriv_eq m]
    simpa only [iteratedDeriv_const,ite_self,abs_zero] using
      (zero_le_one.trans (le_max_left 1 M))
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ : ℝ => (1:ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [he.iteratedDeriv_eq m]
    by_cases hm₀ : m=0
    · simp [hm₀]
    · simp [iteratedDeriv_const,hm₀]

theorem periodize_iteratedDeriv (f : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hleft : ∀ x ≤ ε, f x=0) (hright : ∀ x ≥ 1-ε, f x=0) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (periodize f) x = iteratedDeriv m f (Int.fract x) := by
  let k := ⌊x⌋
  have hk : (k:ℝ) ≤ x ∧ x < (k:ℝ)+1 := Int.floor_eq_iff.mp rfl
  rcases hk.1.eq_or_lt with he|hl
  · have hz : Int.fract x=0 := by unfold Int.fract; exact sub_eq_zero.mpr he.symm
    have hf₀ : f =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hε] with y hy
      exact hleft y hy.le
    have hp₀ : periodize f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (show (k:ℝ)-ε<x by linarith)
        (show x<(k:ℝ)+ε by linarith)] with y hy
      change f (Int.fract y)=0
      by_cases hh : (k:ℝ) ≤ y
      · have hky : ⌊y⌋=k := Int.floor_eq_iff.mpr ⟨hh,by linarith [hy.2]⟩
        apply hleft
        rw [Int.fract,hky]
        linarith [hy.2]
      · have hky : ⌊y⌋=k-1 := Int.floor_eq_iff.mpr (by
          push_cast
          constructor <;> linarith [hy.1,lt_of_not_ge hh])
        apply hright
        rw [Int.fract,hky]
        push_cast
        linarith [hy.1]
    rw [hz,hp₀.iteratedDeriv_eq m,hf₀.iteratedDeriv_eq m]
    simp only [iteratedDeriv_const,ite_self]
  · have hlocal : periodize f =ᶠ[𝓝 x] fun y => f (y-(k:ℝ)) := by
      filter_upwards [Ioo_mem_nhds hl hk.2] with y hy
      change f (Int.fract y)=_
      rw [Int.fract,Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩]
    rw [hlocal.iteratedDeriv_eq m,iteratedDeriv_comp_sub_const]
    rfl

theorem real_jet_product (N : ℕ) {f g : ℝ → ℝ} (hf : ContDiff ℝ (N:ℕ∞) f)
    (hg : ContDiff ℝ (N:ℕ∞) g) {x R A B : ℝ}
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ m ≤ N, |iteratedDeriv m f x| ≤ A*R^m)
    (hb : ∀ m ≤ N, |iteratedDeriv m g x| ≤ B*R^m) :
    ∀ m ≤ N, |iteratedDeriv m (fun x => f x*g x) x| ≤ ((2:ℝ)^N*A*B)*R^m := by
  intro m hm
  have hf' : ContDiffAt ℝ (m:ℕ∞) f x := (hf.of_le (by exact_mod_cast hm)).contDiffAt
  have hg' : ContDiffAt ℝ (m:ℕ∞) g x := (hg.of_le (by exact_mod_cast hm)).contDiffAt
  rw [iteratedDeriv_fun_mul hf' hg']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (m+1), (m.choose j:ℝ)*((A*B)*R^m) := by
      apply sum_le_sum
      intro j hj
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have hsub : j+(m-j)=m := Nat.add_sub_of_le hj'
      have hn := mul_le_mul (ha j (hj'.trans hm)) (hb (m-j) ((Nat.sub_le _ _).trans hm))
        (abs_nonneg _) (by positivity)
      have he : (A*R^j)*(B*R^(m-j))=(A*B)*R^m := by
        rw [← hsub,pow_add]
        simp only [hsub]
        ring
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hn.trans_eq he)
        (Nat.cast_nonneg (α:=ℝ) (m.choose j))
    _ = ((2:ℝ)^m*A*B)*R^m := by
      rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hm) hA) hB) (by positivity)

theorem smoothSaw_jet_budget (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∀ m ≤ N, ∀ x : ℝ, |iteratedDeriv m (smoothSaw ε) x| ≤ C*ε⁻¹^m := by
  obtain ⟨B,hB,hBudget⟩ := smoothTransition_jet_budget N
  let C := ((2:ℝ)^N)^3*B^2
  have hC : 1 ≤ C := by
    unfold C
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_pow₀ (by norm_num)) ) (one_le_pow₀ hB)
  refine ⟨C,hC,?_⟩
  intro ε hε hε' m hm x
  let R := 2/ε
  let a := ε/2
  let d := 1-ε/2
  let f₁ (x : ℝ) := Real.smoothTransition (R*(x-a))
  let f₂ (x : ℝ) := Real.smoothTransition (R*(d-x))
  let g (x : ℝ) := x-1/2
  let f (x : ℝ) := (f₁ x*f₂ x)*g x
  have hR : 0 < R := div_pos (by norm_num) hε
  have hR₁ : 1 ≤ R := (one_le_div hε).mpr (hε'.trans (by norm_num))
  have hleft (y : ℝ) (hy : y ≤ a) : f y=0 := by
    unfold f f₁
    rw [Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hR.le (sub_nonpos.mpr hy)),zero_mul,zero_mul]
  have hright (y : ℝ) (hy : 1-a ≤ y) : f y=0 := by
    unfold f f₂
    rw [Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hR.le (sub_nonpos.mpr hy)),mul_zero,zero_mul]
  have hper : smoothSaw ε=periodize f := by
    funext y
    unfold smoothSaw extendChart periodize f f₁ f₂ g KAM.III.History.LoudPhase.interior a d R
    have h₁ : (Int.fract y-ε/2)/(ε-ε/2)=(2/ε)*(Int.fract y-ε/2) := by field_simp [hε.ne']; ring
    have h₂ : (1-ε/2-Int.fract y)/(1-ε/2-(1-ε))=(2/ε)*(1-ε/2-Int.fract y) := by
      rw [show 1-ε/2-(1-ε)=ε/2 by ring,div_div_eq_mul_div]
      ring
    dsimp only []
    rw [h₁,h₂]
  rw [hper,periodize_iteratedDeriv f (show 0 < a by unfold a; positivity)
    (show a < 1 by unfold a; linarith) hleft hright]
  let y := Int.fract x
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hsm₁ : ContDiff ℝ (N:ℕ∞) f₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hsm₂ : ContDiff ℝ (N:ℕ∞) f₂ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hsmg : ContDiff ℝ (N:ℕ∞) g := contDiff_id.sub contDiff_const
  have hb₁ (n : ℕ) (hn : n ≤ N) : |iteratedDeriv n f₁ y| ≤ B*R^n := by
    unfold f₁
    rw [iteratedDeriv_comp_sub_const n (fun x => Real.smoothTransition (R*x)) a,
      iteratedDeriv_comp_const_mul (Real.smoothTransition.contDiff (n:=(n:ℕ∞))) R,
      abs_mul,abs_of_nonneg (pow_nonneg hR.le _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hBudget n hn _) (pow_nonneg hR.le _)
  have hb₂ (n : ℕ) (hn : n ≤ N) : |iteratedDeriv n f₂ y| ≤ B*R^n := by
    unfold f₂
    rw [iteratedDeriv_comp_const_sub n (fun x => Real.smoothTransition (R*x)) d,
      iteratedDeriv_comp_const_mul (Real.smoothTransition.contDiff (n:=(n:ℕ∞))) R]
    dsimp only [smul_eq_mul]
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_mul,
      abs_of_nonneg (pow_nonneg hR.le _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hBudget n hn _) (pow_nonneg hR.le _)
  have hbg (n : ℕ) (hn : n ≤ N) : |iteratedDeriv n g y| ≤ 1*R^n := by
    have hg' : |iteratedDeriv n g y| ≤ 1 := by
      by_cases h₀ : n=0
      · rw [h₀,iteratedDeriv_zero]
        unfold g
        exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
      · change |iteratedDeriv n (fun x : ℝ => id (x - 1/2)) y| ≤ 1
        rw [iteratedDeriv_comp_sub_const n (id : ℝ → ℝ) (1/2)]
        dsimp only []
        rw [iteratedDeriv_id,if_neg h₀]
        split <;> norm_num
    exact hg'.trans (by rw [one_mul]; exact one_le_pow₀ hR₁)
  have hb₁₂ := real_jet_product N hsm₁ hsm₂ hR.le (zero_le_one.trans hB)
    (zero_le_one.trans hB) hb₁ hb₂
  have hf := real_jet_product N (hsm₁.mul hsm₂) hsmg hR.le
    (by positivity : 0 ≤ (2:ℝ)^N*B*B) zero_le_one hb₁₂ hbg m hm
  change |iteratedDeriv m f y| ≤ C*ε⁻¹^m
  refine hf.trans ?_
  rw [show R=2*ε⁻¹ by unfold R; ring,mul_pow]
  unfold C
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hm
  calc
    _ ≤ ((2:ℝ)^N*((2:ℝ)^N*B*B)*1)*((2:ℝ)^N*ε⁻¹^m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
    _ = _ := by ring

end KAM.III.Profile
