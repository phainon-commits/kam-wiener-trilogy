import KAM.I.DiffSeries
import KAM.I.GridSteps

/-! Quantitative obstruction to fitting a polynomial on the full ball. -/
namespace KAM.I.Grid
open Filter
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem diff_scale (h k : ℝ) (m : ℕ) (g : ℝ → Y) (x : ℝ) :
    diff h m (fun z => k • g z) x = k • diff h m g x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [diff, ih, smul_sub]

/-- Coefficients of the difference quotient written in normalized variables
u α and v β. The last hypothesis is ordinary rectangular convergence, not
a statement about polynomial approximation or finite differences. -/
structure QuotientData (m : ℕ) (F : X → Y) (a b : X) (u v c C K : ℝ) where
  coeff : ℕ → ℕ → Y
  bound : ∀ i j, ‖coeff i j‖ ≤ C*K
  leading : c*K ≤ (m.factorial : ℝ)*‖coeff m 0‖
  expansion : ∀ x y : ℝ, 0 ≤ x → 0 < y → u*x ≤ 1/2 → v*y ≤ 1/2 →
    Tendsto (fun n => rect (m+(n+1)) (n+1) coeff (u*x) (v*y)) atTop
      (nhds (y⁻¹ • (F (x • a+y • b) - F (x • a))))

def cost (m : ℕ) (C : ℝ) := (2:ℝ)^m * (m:ℝ)^m * (4*C) + 1

theorem mixed_lower {m : ℕ} {F : X → Y} {a b : X} {u v c C K h k : ℝ}
    (s : QuotientData m F a b u v c C K)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hK : 0 ≤ K)
    (hh : 0 ≤ h) (hk : 0 < k)
    (hx : u*(m*h) ≤ 1/2) (hy : v*k ≤ 1/2)
    (herr : cost m C*(u*(m*h)+v*k) ≤ c/2) :
    k * ((u*h)^m * (c/2*K)) ≤ ‖mixed m a (k • b) h F‖ := by
  let g : ℝ → Y := fun x => k⁻¹ • (F (x • a+k • b) - F (x • a))
  have hmix : mixed m a (k • b) h F = k • diff h m g 0 := by
    rw [← diff_scale]
    simp only [mixed, g, smul_inv_smul₀ hk.ne']
  have hlim := rect_limit_bound (g := g) m s.bound hu hh hx
    (show |v*k| ≤ 1/2 by rw [abs_of_nonneg (by positivity)]; exact hy)
    (fun j hj => s.expansion (j*h) k (by positivity) hk (le_trans (by gcongr) hx) hy)
  rw [abs_of_nonneg (by positivity : 0 ≤ v*k)] at hlim
  rw [hmix, norm_smul, Real.norm_of_nonneg hk.le]
  apply mul_le_mul_of_nonneg_left _ hk.le
  have he := (norm_sub_norm_le ((m.factorial * (u*h)^m : ℝ) • s.coeff m 0)
    (diff h m g 0))
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by positivity)] at he
  have hh' : 2^m * ((u*(m*h))^m * (4*(C*K)*(u*(m*h)+v*k))) ≤
      (u*h)^m * (c/2*K) := by
    have he' : (2:ℝ)^m * (m:ℝ)^m * (4*C)*(u*(m*h)+v*k) ≤ c/2 := by
      unfold cost at herr
      linarith [show 0 ≤ u*(m*h)+v*k by positivity]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' hK)
      (show 0 ≤ (u*h)^m by positivity))
    apply le_of_eq
    rw [show (u*(m*h))^m = (m:ℝ)^m*(u*h)^m by rw [← mul_pow]; congr 1; ring]
    ring
  have hlead := mul_le_mul_of_nonneg_left s.leading (show 0 ≤ (u*h)^m by positivity)
  linarith [hlim.trans hh']

/-- Constants are chosen before the force map, frequency, radius, and approximant. -/
theorem uniform_lower (m : ℕ) {A D C c : ℝ} (ha : 0 < A) (hd : 0 < D)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t q K : ℝ) (F P : X → Y) (a b : X) (M : ℝ),
      0 < t → 0 < q → 0 ≤ K → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      QuotientData m F a b (A*q) (D*min q (1/t)) c C K →
      DegreeLE m P → (∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ M) →
      δ * t * K * min 1 (t*q)^m ≤ M := by
  obtain ⟨κ,hκ,hstep⟩ := choose_steps m ha hd (show 0 < cost m C by unfold cost; positivity) hc
  refine ⟨κ * (A*κ)^m * (c/2) / 2^(m+1), by positivity, ?_⟩
  intro t q K F P a b M ht hq hK h1 h2 s hp hM
  obtain ⟨hh,hk,ht',hx,_,hy,he,hs⟩ := hstep t q ht hq
  have hboth := (mixed_lower s (by positivity) (by positivity) hK hh.le hk hx hy he).trans
    (grid_bound hp h1 h2 hh.le hk.le ht' hM)
  rw [hs] at hboth
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(m+1) by positivity)
  refine le_trans ?_ hboth
  rw [mul_pow]
  apply le_of_eq
  field_simp
  simp only [mul_pow]
  ring

end KAM.I.Grid
