import KAM.I.DiffSeries
import KAM.I.GridSteps

/-! The bounded-frequency branch of the lower estimate, using a single real ray. -/
namespace KAM.I.Grid
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in
theorem diff_shift (h k : ℝ) (m : ℕ) (f : ℝ → Y) (x : ℝ) :
    diff h m (fun z => f (z+k)) x = diff h m f (x+k) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [diff, ih]
    rw [show x+h+k=x+k+h by ring]

omit [NormedSpace ℝ Y] in
theorem mixed_ray (h : ℝ) (m : ℕ) (F : X → Y) (a : X) :
    mixed m a (h • a) h F = diff h (m+1) (fun z => F (z • a)) 0 := by
  unfold mixed
  simp_rw [← add_smul]
  rw [diff_sub, diff_shift h h m (fun z => F (z • a)), diff]

/-- Remainder estimate along a ray; only the norm bound on the real segment is used. -/
theorem ray_test {m : ℕ} {F P : X → Y} {a : X} {h M R : ℝ}
    (hp : DegreeLE m P) (ha : ‖a‖ ≤ 1) (hh : 0 ≤ h)
    (err : ∀ x, ‖x‖ ≤ (m+1:ℝ)*h → ‖F x - P x‖ ≤ M)
    (c : ℕ → Y) (v : Y)
    (hr : ∀ z : ℝ, 0 ≤ z → z ≤ (m+1:ℝ)*h →
      ‖F (z • a) - (row (m+1) c z + z^(m+1) • v)‖ ≤ R) :
    ((m+1).factorial : ℝ) * h^(m+1) * ‖v‖ ≤ 2^(m+1)*(M+R) := by
  have hu := grid_bound hp ha ha hh hh (le_of_eq (show m*h+h=(m+1:ℝ)*h by ring)) err
  rw [mixed_ray] at hu
  have htail := diff_norm h (m+1)
    (fun z => F (z • a) - (row (m+1) c z + z^(m+1) • v)) 0 R (by
      intro j hj
      rw [zero_add]
      exact hr _ (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh))
  have hz : diff h (m+1) (fun z => row (m+1) c z) 0 = 0 := by
    simpa only [one_mul] using row_kill (m+1) c 1 h 0
  rw [diff_sub, diff_add, hz, zero_add, diff_smul h (m+1) (fun z => z^(m+1)),
    diff_pow_eq] at htail
  have he := norm_sub_norm_le ((↑(m+1).factorial * h^(m+1) : ℝ) • v)
    (diff h (m+1) (fun z => F (z • a)) 0)
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by positivity)] at he
  linarith

/-- A quantitative nonzero ray test, scaling the spacing with t. -/
theorem ray_lower {m : ℕ} {F P : X → Y} {a : X} {t M : ℝ}
    (hp : DegreeLE m P) (ha : ‖a‖ ≤ 1) (ht : 0 < t)
    (err : ∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ M)
    (c : ℕ → Y) (v : Y)
    (hr : ∀ z : ℝ, 0 ≤ z → z ≤ t →
      ‖F (z • a) - (row (m+1) c z + z^(m+1) • v)‖ ≤
        ((m+1).factorial : ℝ) * (t / (m+1:ℝ))^(m+1) * ‖v‖ / 2^(m+2)) :
    ((m+1).factorial : ℝ) * (t / (m+1:ℝ))^(m+1) * ‖v‖ / 2^(m+2) ≤ M := by
  have hscale : (m+1:ℝ)*(t/(m+1:ℝ)) = t := by field_simp
  have he := ray_test (h := t/(m+1:ℝ)) hp ha (by positivity)
    (by rw [hscale]; exact err) c v (by rw [hscale]; exact hr)
  rw [div_le_iff₀ (by positivity : (0:ℝ)<2^(m+2))]
  rw [show (2:ℝ)^(m+2) = 2^(m+1)*2 by ring] at he ⊢
  field_simp at he
  nlinarith

/-- A real Peano expansion on one ray, including its first nonzero test term. -/
structure RayData (m : ℕ) (F : X → Y) (a : X) where
  coeff : ℕ → Y
  v : Y
  nz : v ≠ 0
  remainder : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ z : ℝ, 0 ≤ z → z ≤ r →
    ‖F (z • a) - (row (m+1) coeff z + z^(m+1) • v)‖ ≤ ε*z^(m+1)

theorem ray_uniform {m : ℕ} {F : X → Y} {a : X} (ha : ‖a‖ ≤ 1) (s : RayData m F a) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ (t : ℝ) (P : X → Y) (M : ℝ), 0 < t → t ≤ r →
      DegreeLE m P → (∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ M) → δ*t^(m+1) ≤ M := by
  let δ := ((m+1).factorial : ℝ) * (1 / (m+1:ℝ))^(m+1) * ‖s.v‖ / 2^(m+2)
  have hd : 0 < δ := by
    have hv := norm_pos_iff.mpr s.nz
    unfold δ
    positivity
  obtain ⟨r,hr,he⟩ := s.remainder δ hd
  refine ⟨δ,r,hd,hr,?_⟩
  intro t P M ht ht' hp hM
  have hs : δ*t^(m+1) = ((m+1).factorial : ℝ) * (t / (m+1:ℝ))^(m+1) *
      ‖s.v‖ / 2^(m+2) := by
    unfold δ
    rw [show t / (m+1:ℝ) = t * (1 / (m+1:ℝ)) by ring, mul_pow]
    ring
  rw [hs]
  apply ray_lower hp ha ht hM s.coeff s.v
  intro z hz hz'
  rw [← hs]
  exact (he z hz (hz'.trans ht')).trans (by gcongr)

end KAM.I.Grid
