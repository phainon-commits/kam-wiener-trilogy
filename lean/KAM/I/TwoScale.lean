import KAM.I.SmallInverse

/-! Two-power bound for the difference inverse, including a = b. -/
noncomputable section
namespace KAM.I.Strip

def twoScale (a b V t σ : ℝ) : ℝ :=
  Real.sqrt V * σ ^ (-(a/2)) * Real.sqrt (1 + (σ/t)^b)

def twoCost (a : ℝ) : ℝ := blockFactor a 1 * 2^(a/2)

def TwoMajorant (ω a b V t : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k →
    ((chord ω k)⁻¹)^2 ≤ V*((k:ℝ)^a + t^(-b)*(k:ℝ)^(a-b))

variable {ω a b V t σ ρ M : ℝ} {f : Seq}

theorem twoScale_pos (a b : ℝ) (hV : 0 < V) (ht : 0 < t) (hs : 0 < σ) :
    0 < twoScale a b V t σ := by unfold twoScale; positivity

theorem twoCost_pos (ha : 0 ≤ a) : 0 < twoCost a :=
  mul_pos (blockFactor_pos ha zero_lt_one) (by positivity)

theorem rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x^(a/2))^2 = x^a := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem twoScale_sq (a b : ℝ) (hV : 0 ≤ V) (ht : 0 < t) (hs : 0 < σ) :
    twoScale a b V t σ ^ 2 = V * (σ^a)⁻¹ * (1 + (σ/t)^b) := by
  rw [twoScale, mul_pow, mul_pow, Real.sq_sqrt hV, Real.sq_sqrt (by positivity),
    Real.rpow_neg hs.le, inv_pow, rpow_half_sq hs.le]

theorem twoScale_major {x y : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) (hV : 0 ≤ V)
    (ht : 0 < t) (hs : 0 < σ) (hy : 1 ≤ y) (hx : 0 ≤ x) (hr : x ≤ y/σ) :
    V * (x^a + t^(-b)*x^(a-b)) ≤ (twoScale a b V t σ * y^(a/2))^2 := by
  have h0 : 0 < y := zero_lt_one.trans_le hy
  have h1 := Real.rpow_le_rpow hx hr (hb.trans ha)
  have h2 := Real.rpow_le_rpow hx hr (sub_nonneg.mpr ha)
  rw [Real.div_rpow h0.le hs.le] at h1 h2
  have h3 : x^(a-b) ≤ y^a / σ^(a-b) :=
    h2.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hy (sub_le_self a hb)) (by positivity))
  apply (mul_le_mul_of_nonneg_left (add_le_add h1
    (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ t^(-b)))) hV).trans_eq
  rw [mul_pow, twoScale_sq a b hV ht hs, rpow_half_sq h0.le, Real.rpow_neg ht.le,
    Real.rpow_sub hs, Real.div_rpow hs.le ht.le]
  field_simp

theorem TwoMajorant.all (h : TwoMajorant ω a b V t) (k : ℤ) (hk : k ≠ 0) :
    ((chord ω k)⁻¹)^2 ≤ V*(|(k:ℝ)|^a + t^(-b)*|(k:ℝ)|^(a-b)) := by
  have he := h k.natAbs (Int.natAbs_pos.mpr hk)
  have h₁ : chord ω k.natAbs = chord ω k := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 k with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, chord_neg]
  rw [h₁, show (k.natAbs:ℝ) = |(k:ℝ)| by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]] at he
  exact he

theorem TwoMajorant.separated (h : TwoMajorant ω a b V t)
    (hω : ∀ k ≠ 0, 0 < chord ω k) (hb : 0 ≤ b) (ha : b ≤ a)
    (hV : 0 < V) (ht : 0 < t) (hs : 0 < σ) :
    Separated ω a (1/σ) (2^(a/2)*twoScale a b V t σ) {k | k ≠ 0} := by
  intro j _ _ _ k hk hr
  have hy : 1 ≤ 2*((j:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [← mul_assoc, mul_one_div] at hr
  have hx := (h.all k hk).trans
    (twoScale_major hb ha hV.le ht hs hy (abs_nonneg _) hr)
  rw [Real.mul_rpow (by norm_num) (by positivity : 0 ≤ (j:ℝ)+1),
    ← mul_assoc, mul_comm (twoScale _ _ _ _ _)] at hx
  have hp := twoScale_pos a b hV ht hs
  exact (inv_le_iff_one_le_mul₀ (hω k hk)).mp (le_of_sq_le_sq hx (by positivity))

theorem TwoMajorant.inverse_bound (h : TwoMajorant ω a b V t)
    (hω : ∀ k ≠ 0, 0 < chord ω k) (hb : 0 ≤ b) (ha : b ≤ a)
    (hV : 0 < V) (ht : 0 < t) (hs : 0 < σ)
    (hf : Energy ρ f M) (back : Bool) :
    Mem (ρ-σ) (inverse back ω f) ∧
    size (ρ-σ) (inverse back ω f) ≤ twoCost a * twoScale a b V t σ * M := by
  have hp := twoScale_pos a b hV ht hs
  have hi := (h.separated hω hb ha hV ht hs).inverse_all (hb.trans ha)
    zero_lt_one (by positivity) (by positivity) (by simp : 1/(1/σ) ≤ σ) hf back
  exact ⟨hi.1,hi.2.trans_eq (by unfold twoCost; ring)⟩

/-- Paper I, strip lemma. The first pair of estimates uses a bound on
the open strip. The second uses the Wiener norm at its full width. -/
theorem strip_inverse (a b : ℝ) (hb : 0 ≤ b) (ha : b ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω V t ρ σ : ℝ}, Irrational ω → 0 < V → 0 < t →
      TwoMajorant ω a b V t → 0 < σ → σ < ρ → ∀ (back : Bool) (f : Seq),
      let v := inverse back ω f
      let cost := C * Real.sqrt V * σ ^ (-(a/2)) * Real.sqrt (1+(σ/t)^b)
      ((∀ r : ℝ, 0 ≤ r → r < ρ → Mem r f) → ∀ M : ℝ,
        (∀ z : ℂ, |z.im| < ρ → ‖eval f z‖ ≤ M) →
        Mem (ρ-σ) v ∧ size (ρ-σ) v ≤ cost * M) ∧
      (Mem ρ f → Mem (ρ-σ) v ∧ size (ρ-σ) v ≤ cost * size ρ f) := by
  refine ⟨twoCost a, twoCost_pos (hb.trans ha),?_⟩
  intro ω V t ρ σ hi hV ht h hs hρ back f
  have hω : ∀ k ≠ 0, 0 < chord ω k := fun _ hk => chord_pos hi hk
  have he : twoCost a * Real.sqrt V * σ ^ (-(a/2)) * Real.sqrt (1+(σ/t)^b) =
      twoCost a * twoScale a b V t σ := by unfold twoScale; ring
  dsimp only
  rw [he]
  exact ⟨fun hf _ hm => h.inverse_bound hω hb ha hV ht hs
    (energy_open (hs.trans hρ) hf hm) back,
    fun hf => h.inverse_bound hω hb ha hV ht hs hf.energy back⟩

end KAM.I.Strip
