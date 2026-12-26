import KAM.III.Profile

/-! Elementary numerical weight bounds used in the variational argument. -/
noncomputable section
namespace KAM.III.Profile

theorem golden_tight : (0.618:ℝ) < golden ∧ golden < 0.619 := by
  have hl : (2.236:ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 5 < (2.238:ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold golden
  constructor <;> linarith

theorem harmonic_quadratic {a : ℝ} (ha : 0 < a) :
    (∑' n : ℕ, ((a+n)^2)⁻¹) ≤ (a^2)⁻¹+a⁻¹ := by
  let f := fun n : ℕ => ((a+n)^2)⁻¹
  let g := fun n : ℕ => (a+n)⁻¹
  have hstep (n : ℕ) : f (n+1) ≤ g n-g (n+1) := by
    dsimp [f,g]
    push_cast
    have h₀ : 0 < a+(n:ℝ) := by positivity
    have h₁ : 0 < a+(n:ℝ)+1 := by positivity
    calc
      _ ≤ (a+(n:ℝ))⁻¹*(a+(n:ℝ)+1)⁻¹ := by
        rw [← add_assoc a (n:ℝ) 1,pow_two,mul_inv]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ h₀ (show a+(n:ℝ) ≤ a+(n:ℝ)+1 by linarith))
          (inv_nonneg.mpr h₁.le)
      _ = _ := by field_simp [h₀.ne',h₁.ne']; ring
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, f n ≤ f 0+g 0 := by
    cases N with
    | zero => exact by simp [f,g]; positivity
    | succ N =>
      rw [Finset.sum_range_succ']
      have ht : ∑ n ∈ Finset.range N, (g n-g (n+1)) = g 0-g N := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ,ih]; ring
      have h := (Finset.sum_le_sum (s:=Finset.range N) (fun n _ => hstep n)).trans_eq ht
      have hk : 0 ≤ g N := inv_nonneg.mpr (by positivity)
      linarith
  have h := Real.tsum_le_of_sum_range_le (fun n => inv_nonneg.mpr (sq_nonneg (a+(n:ℝ)))) hsum
  simpa [f,g] using h

theorem w_peak (j : ℤ) : w j ≤ W := by
  obtain ⟨h₀,h₁⟩ := golden_tight
  have hbest : 1-golden ≤ |(j:ℝ)-golden| := by
    rcases (show j ≤ 0 ∨ 1 ≤ j by omega) with h|h
    · have hj : (j:ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (j:ℝ)-golden ≤ 0)]
      linarith
    · have hj : (1:ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)-golden)]
      linarith
  unfold W w
  norm_cast
  apply inv_anti₀ (sq_pos_of_pos (by linarith : 0 < 1-golden))
  rw [← sq_abs ((j:ℝ)-golden)]
  exact pow_le_pow_left₀ (by linarith) hbest _

theorem weight_interval_upper (j : ℤ) {a : ℝ} (ha : 0 < a) (hj : a ≤ |(j:ℝ)-golden|) :
    w j ≤ (a^2)⁻¹ := by
  unfold w
  apply inv_anti₀ (sq_pos_of_pos ha)
  rw [← sq_abs ((j:ℝ)-golden)]
  exact pow_le_pow_left₀ ha.le hj _

theorem mass_lt : mass < 12 := by
  obtain ⟨hτ,hτ'⟩ := golden_tight
  let u := fun n : ℕ => w (n:ℤ)
  let v := fun n : ℕ => w (-((n:ℤ)+1))
  have hu : Summable u := weight_summable.comp_injective Nat.cast_injective
  have hv : Summable v := weight_summable.comp_injective (fun _ _ he => by simpa using he)
  have hw₀ : w 0 ≤ (0.618^2:ℝ)⁻¹ := by
    apply weight_interval_upper 0 (by norm_num)
    rw [Int.cast_zero,zero_sub,abs_neg,abs_of_pos (by linarith : 0 < golden)]
    exact hτ.le
  have hw₁ : w 1 ≤ (0.381^2:ℝ)⁻¹ := by
    apply weight_interval_upper 1 (by norm_num)
    rw [Int.cast_one,abs_of_pos (by linarith : 0 < 1-golden)]
    linarith
  have hp := harmonic_quadratic (a:=2-golden) (by linarith)
  have hn := harmonic_quadratic (a:=1+golden) (by linarith)
  have htail (n : ℕ) : u (n+2) = (((2-golden)+(n:ℝ))^2)⁻¹ := by
    unfold u w
    push_cast
    congr 2
    ring
  have hnegative (n : ℕ) : v n = (((1+golden)+(n:ℝ))^2)⁻¹ := by
    unfold v w
    push_cast
    rw [show -((n:ℝ)+1)-golden = -((1+golden)+(n:ℝ)) by ring,neg_sq]
  have h₂ : ((2-golden)^2)⁻¹ + (2-golden)⁻¹ ≤ ((1.381:ℝ)^2)⁻¹+(1.381:ℝ)⁻¹ := by
    have h : (1.381:ℝ) ≤ 2-golden := by linarith
    exact add_le_add (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h _))
      (inv_anti₀ (by norm_num) h)
  have hneg : ((1+golden)^2)⁻¹ + (1+golden)⁻¹ ≤ ((1.618:ℝ)^2)⁻¹+(1.618:ℝ)⁻¹ := by
    have h : (1.618:ℝ) ≤ 1+golden := by linarith
    exact add_le_add (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h _))
      (inv_anti₀ (by norm_num) h)
  unfold mass
  rw [tsum_of_nat_of_neg_add_one hu hv, ← hu.sum_add_tsum_nat_add 2]
  change (∑ n ∈ Finset.range 2, u n) + (∑' n, u (n+2)) + (∑' n, v n) < 12
  simp_rw [htail,hnegative]
  norm_num [Finset.sum_range_succ, u]
  linarith only [hp,hn,h₂,hneg,hw₀,hw₁]

end KAM.III.Profile
