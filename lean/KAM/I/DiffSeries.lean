import KAM.I.Diff

/-! Bivariate Cauchy estimates, normalized to unit radii. -/
namespace KAM.I.Grid
open Filter
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def row (n : ℕ) (a : ℕ → Y) (x : ℝ) : Y :=
  ∑ i ∈ Finset.range n, x^i • a i

theorem row_step (n : ℕ) (a : ℕ → Y) (x : ℝ) :
    row (n+1) a x = a 0 + x • row n (fun i => a (i+1)) x := by
  unfold row
  rw [Finset.sum_range_succ', add_comm, Finset.smul_sum]
  simp only [pow_zero, one_smul, pow_succ', mul_smul]

theorem row_norm {a : ℕ → Y} {x B : ℝ} (hx : |x| ≤ 1/2)
    (ha : ∀ i, ‖a i‖ ≤ B) (n : ℕ) : ‖row n a x‖ ≤ 2*B := by
  have hb := (norm_nonneg _).trans (ha 0)
  induction n generalizing a with
  | zero => simp only [row, Finset.range_zero, Finset.sum_empty, norm_zero]; positivity
  | succ n ih =>
    rw [row_step]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    have hh := ih (a := fun i => a (i+1)) (fun i => ha (i+1))
    have ht := mul_le_mul hx hh (norm_nonneg _) (by norm_num)
    linarith [ha 0]

theorem row_err {a : ℕ → Y} {x B : ℝ} (hx : |x| ≤ 1/2)
    (ha : ∀ i, ‖a i‖ ≤ B) (n : ℕ) :
    ‖row (n+1) a x - a 0‖ ≤ |x| * (2*B) := by
  rw [row_step, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (row_norm hx (a := fun i => a (i+1)) (fun i => ha (i+1)) n) (abs_nonneg _)

def rect (p q : ℕ) (c : ℕ → ℕ → Y) (x y : ℝ) : Y :=
  row p (fun i => row q (c i) y) x

theorem rect_err {c : ℕ → ℕ → Y} {x y B : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (hc : ∀ i j, ‖c i j‖ ≤ B) (n : ℕ) :
    ‖rect (n+1) (n+1) c x y - c 0 0‖ ≤ 4*B*(|x|+|y|) := by
  have hb := (norm_nonneg _).trans (hc 0 0)
  unfold rect
  apply (norm_sub_le_norm_sub_add_norm_sub _ (row (n+1) (c 0) y) _).trans
  have hh := row_err hx (a := fun i => row (n+1) (c i) y)
    (fun i => row_norm hy (hc i) (n+1)) n
  nlinarith [row_err hy (hc 0) n, mul_nonneg hb (abs_nonneg y)]

theorem row_split (m n : ℕ) (a : ℕ → Y) (x : ℝ) :
    row (m+n) a x = row m a x + x^m • row n (fun i => a (m+i)) x := by
  unfold row
  rw [Finset.sum_range_add, Finset.smul_sum]
  simp only [pow_add, mul_smul]

theorem row_kill (m : ℕ) (a : ℕ → Y) (u h x : ℝ) :
    diff h m (fun z => row m a (u*z)) x = 0 := by
  unfold row
  rw [diff_sum _ (fun i => fun z : ℝ => (u*z)^i • a i)]
  refine Finset.sum_eq_zero ?_
  intro i hi
  simp_rw [mul_comm u _, mul_pow, mul_smul]
  rw [diff_smul h m (fun z => z^i), diff_pow_lt h (Finset.mem_range.mp hi), zero_smul]

omit [NormedSpace ℝ Y] in
theorem diff_add (h : ℝ) (m : ℕ) (f g : ℝ → Y) (x : ℝ) :
    diff h m (fun z => f z + g z) x = diff h m f x + diff h m g x := by
  induction m generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [diff, ih]
    exact add_sub_add_comm _ _ _ _

theorem rect_diff (m n : ℕ) (c : ℕ → ℕ → Y) (u y h : ℝ) :
    diff h m (fun z => rect (m+n) n c (u*z) y) 0 =
    diff h m (fun z => (u*z)^m • rect n n (fun i => c (m+i)) (u*z) y) 0 := by
  unfold rect
  simp_rw [row_split m n]
  rw [diff_add, row_kill, zero_add]

omit [NormedSpace ℝ Y] in
theorem diff_limit {f : ℕ → ℝ → Y} {g : ℝ → Y} (m : ℕ) (h x : ℝ)
    (hf : ∀ j : ℕ, j ≤ m → Tendsto (fun n => f n (x+j*h)) atTop (nhds (g (x+j*h)))) :
    Tendsto (fun n => diff h m (f n) x) atTop (nhds (diff h m g x)) := by
  induction m generalizing x with
  | zero => simpa [diff] using hf 0 le_rfl
  | succ m ih =>
    simp only [diff]
    refine Tendsto.sub (ih (x+h) ?_) (ih x (fun j hj => hf j (by omega)))
    intro j hj
    rw [show x+h+j*h = x+↑(j+1)*h by push_cast; ring]
    exact hf _ (by omega)

/-- After differencing, only powers with first index at least m are relevant.
The (m,0) coefficient of the quotient is the (m,1) term of the response. -/
theorem rect_limit_bound {c : ℕ → ℕ → Y} {g : ℝ → Y} {u y B h : ℝ} (m : ℕ)
    (hc : ∀ i j, ‖c i j‖ ≤ B)
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hx : u*(m*h) ≤ 1/2) (hy : |y| ≤ 1/2)
    (hg : ∀ j : ℕ, j ≤ m → Tendsto
      (fun n => rect (m+(n+1)) (n+1) c (u*(j*h)) y)
      atTop (nhds (g (j*h)))) :
    ‖diff h m g 0 - (m.factorial * (u*h)^m : ℝ) • c m 0‖ ≤
      2^m * ((u*(m*h))^m * (4*B*(u*(m*h)+|y|))) := by
  have hb := (norm_nonneg _).trans (hc 0 0)
  let f : ℕ → ℝ → Y := fun n z => rect (m+(n+1)) (n+1) c (u*z) y
  have hlim := diff_limit (f := f) (g := g) m h 0 (by
    intro j hj
    simpa only [f, zero_add] using hg j hj)
  apply le_of_tendsto (hlim.sub_const ((m.factorial * (u*h)^m : ℝ) • c m 0)).norm
  refine Eventually.of_forall ?_
  intro n
  have hmain :
      (m.factorial * (u*h)^m : ℝ) • c m 0 =
        diff h m (fun z => (u*z)^m • c m 0) 0 := by
    simp_rw [mul_comm u _, mul_pow, mul_smul]
    rw [diff_smul h m (fun z => z^m), diff_pow_eq, smul_smul, smul_smul, mul_assoc]
  change ‖diff h m (f n) 0 - _‖ ≤ _
  unfold f
  rw [rect_diff m (n+1), hmain, ← diff_sub]
  apply diff_norm
  intro j hj
  simp only [zero_add, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ u*(j*h))]
  have hj' : u*(j*h) ≤ u*(m*h) := by gcongr
  have hsmall : |u*(j*h)| ≤ 1/2 := by rw [abs_of_nonneg (by positivity)]; exact hj'.trans hx
  have he := rect_err (c := fun i => c (m+i)) hsmall hy (fun i => hc (m+i)) n
  rw [Nat.add_zero, abs_of_nonneg (by positivity : 0 ≤ u*(j*h))] at he
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hj' m) _ (norm_nonneg _) (by positivity)
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add_left hj' _) (by positivity))

end KAM.I.Grid
