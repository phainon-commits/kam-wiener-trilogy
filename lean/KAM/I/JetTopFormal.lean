import KAM.I.JetSignInverse

/-! Real two-frequency forcing. The top low row and the top row linear
in the high amplitude attain the predicted quantitative star bounds. -/
namespace KAM.I.Jet
open Strip

theorem formal_step (ω : ℝ) (T : Finset ℤ) (f : Seq) {n j : ℕ} (hj : j < n) :
    formal ω T f n (j+1) =
    Coeff.invertOffZero (divisor ω) (composition T f (formal ω T f n) n j) := by
  change iterate ω T f n n (j+1) = _
  rw [← stable ω T f n n (j+1) hj hj]
  rfl

variable {p : ℤ} {x y : ℝ} {n j : ℕ} {T : Finset ℤ}

theorem formal_front (ω : ℝ) (hp : 1 < p) (ht : 1 ∈ T) (hp' : p ∈ T)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hj : j < n) :
    Front (p-1) (fun t => formal ω T (pair p x y t) n (j+1)) (j+1) (-(phase^j))
      (gap ω (j+1)*(x*((gap ω 1*x)^j / j.factorial)))
      (gap ω (p+j)*(y*(((p:ℝ)*(gap ω 1*x))^j / j.factorial))) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hu := mul_nonneg (gap_nonneg ω 1) hx
    have h : LowRows (p-1) (fun t => formal ω T (pair p x y t) n) j (gap ω 1*x) := by
      intro i hi
      have h0 := gap_nonneg ω (i+1)
      have h1 := gap_nonneg ω (p+i)
      have h2 : 0 ≤ (p:ℝ) := by exact_mod_cast (show 0 ≤ p by omega)
      apply (ih i hi (hi.trans hj)).weaken
      · split
        · subst i; simp
        · positivity
      · positivity
    have he := (pair_source hp ht hp' hx hy hu hj h).invert ω (by omega) (by omega)
    rw [show (j:ℤ)+1+(p-1)=p+j by omega] at he
    simp_rw [formal_step ω T _ hj]
    exact he

theorem phase_norm : ‖phase‖ = 2*Real.pi := by
  simp [phase,mode,Complex.norm_real,Real.norm_eq_abs,Real.pi_pos.le]

theorem Top.amplitude {a : Seq} {j : ℕ} {k : ℤ} {r : ℝ}
    (h : Top a k (-(phase^j)) r) (hr : 0 ≤ r) :
    (2*Real.pi)^j*r ≤ ‖a k‖ := by
  obtain ⟨_,x,hx,he⟩ := h
  rw [he,norm_mul,norm_neg,norm_pow,phase_norm,Complex.norm_real,Real.norm_of_nonneg (hr.trans hx)]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

end KAM.I.Jet
