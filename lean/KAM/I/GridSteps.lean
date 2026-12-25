import KAM.I.DiffPolynomial

/-! Real nodes at the two physical scales. -/
namespace KAM.I.Grid
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem grid_bound {m : ℕ} {a b : X} {h k t M : ℝ} {F P : X → Y}
    (hp : DegreeLE m P) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (ht : m*h+k ≤ t)
    (herr : ∀ x, ‖x‖ ≤ t → ‖F x - P x‖ ≤ M) :
    ‖mixed m a (k • b) h F‖ ≤ 2^(m+1)*M := by
  have node : ∀ j : ℕ, j ≤ m → ‖(j*h) • a‖ ≤ m*h := by
    intro j hj
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ j*h)]
    exact (mul_le_of_le_one_right (by positivity) ha).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh)
  apply mixed_le hp a (k • b) h F M
  · exact fun j hj => herr _ ((node j hj).trans (by linarith))
  · intro j hj
    apply herr
    apply (norm_add_le _ _).trans
    rw [norm_smul k b, Real.norm_of_nonneg hk]
    exact (add_le_add (node j hj) (mul_le_of_le_one_right hk hb)).trans ht

/-- A common small factor works for every q and t. The inverse radii are
A q and D min(q,1/t). B is an extra bound for the normalized tail. -/
theorem choose_steps (m : ℕ) {A D B c : ℝ} (ha : 0 < A) (hd : 0 < D)
    (hb : 0 < B) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t q : ℝ, 0 < t → 0 < q →
      let h := κ * min t (1/q)
      let k := κ * t
      let u := A*q
      let y := D * min q (1/t) * k
      0 < h ∧ 0 < k ∧ m*h+k ≤ t ∧
      u*(m*h) ≤ 1/2 ∧ 0 ≤ y ∧ y ≤ 1/2 ∧
      B*(u*(m*h)+y) ≤ c/2 ∧ u*h = A*κ*min 1 (t*q) := by
  let W := A*m+D
  have hw : 0 < W := by unfold W; positivity
  let κ := min (1/((m:ℝ)+1)) (min ((1/2)/W) (c/2/(B*W)))
  have hκ : 0 < κ := by unfold κ; positivity
  have hs : ((m:ℝ)+1)*κ ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)]
    exact min_le_left _ _
  have hW : W*κ ≤ 1/2 := by
    rw [mul_comm, ← le_div_iff₀ hw]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hB : B*(W*κ) ≤ c/2 := by
    rw [← mul_assoc, mul_comm, ← le_div_iff₀ (mul_pos hb hw)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ,hκ,?_⟩
  intro t q ht hq h k u y
  have hh : 0 < h := by unfold h; positivity
  have hk : 0 < k := mul_pos hκ ht
  have hy : 0 ≤ y := by unfold y; positivity
  have hmin : min t (1/q)*q = min 1 (t*q) := by
    rw [min_mul_of_nonneg _ _ hq.le, div_mul_cancel₀ _ hq.ne', min_comm]
  have hscale : u*h = A*κ*min 1 (t*q) := by
    unfold u h
    rw [← hmin]
    ring
  have hy' : y ≤ D*κ := by
    calc
      y ≤ D*(1/t)*k := by unfold y; gcongr; exact min_le_right _ _
      _ = D*κ := by unfold k; field_simp
  have hu : u*(m*h) ≤ A*m*κ := by
    rw [mul_left_comm, hscale]
    calc
      _ ≤ (m:ℝ) * (A*κ*1) := by gcongr; exact min_le_left _ _
      _ = _ := by ring
  have hs' : u*(m*h)+y ≤ W*κ := by
    unfold W
    rw [add_mul]
    exact add_le_add hu hy'
  have hp : 0 ≤ u*(m*h) := by unfold u; positivity
  refine ⟨hh,hk,?_,by linarith,hy,by linarith,
    (mul_le_mul_of_nonneg_left hs' hb.le).trans hB,hscale⟩
  calc
    _ ≤ (m:ℝ)*(κ*t)+κ*t := by unfold h k; gcongr; exact min_le_left _ _
    _ = ((m:ℝ)+1)*κ*t := by ring
    _ ≤ t := mul_le_of_le_one_left ht.le hs
end KAM.I.Grid
