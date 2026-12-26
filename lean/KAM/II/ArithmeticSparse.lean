import KAM.II.ArithmeticUpper

/-! The empty maximum is represented by the zero row. -/
noncomputable section
namespace KAM.II
open I I.Strip
open Wiener (X proj)

variable {ω τ γ C r s t U D B : ℝ} {N P q : ℕ} {ok : X → Prop}

theorem le_singleMaximum (ω r : ℝ) (P : ℕ) (hq : q ≤ N) :
    singletonWeight ω r P q ≤ singleMaximum ω r P N :=
  le_ciSup (Set.finite_range (fun i : Fin (N+1) =>
    singletonWeight ω r P i.val)).bddAbove ⟨q,Nat.lt_succ_of_le hq⟩

theorem singleMaximum_attained (ω r : ℝ) (P N : ℕ) :
    ∃ q : ℕ, q ≤ N ∧ singleMaximum ω r P N = singletonWeight ω r P q := by
  let a := fun i : Fin (N+1) => singletonWeight ω r P i.val
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hi := Nat.le_of_lt_succ i.isLt
  exact ⟨i.val,hi,le_antisymm (ciSup_le fun j => hm j (Finset.mem_univ j))
    (le_singleMaximum ω r P hi)⟩

theorem zero_envelope (w : Window ω N) (h : Assumptions ω τ γ r s) (t : ℝ) :
    w.envelope (r-s) t (singletonWeight ω r w.P 0) = rho ω (r-s) N := by
  simp only [Window.envelope,singletonWeight,K_zero,mul_zero,Real.sqrt_zero,zero_div,
    max_eq_left (h.rho_pos N).le]

namespace ArithmeticRegime
variable (a : ArithmeticRegime ω τ γ C r s t U D) (w : Window ω N)

include a w

theorem lambda_sparse :
    actualLambda ω r s N (Sparse 1) t ≤ arithmeticUpper τ γ r s U *
      w.envelope (r-s) t (singleMaximum ω r w.P N) := by
  apply a.cap_tests (sparse_zero 1)
  intro g hg i
  have h₁ := (arithmeticUpper_ge τ γ r s a.up).1
  rcases hg.2.1.one_cases hg.2.2 with rfl|⟨q,hq,hn,hm⟩
  · have he : ‖Hidden.v ω r s 0 i‖ = K ω (r-s) i.L :=
      cosine_gain a.regime a.data.irr a.data.out i.pos i.z i.unit
    rw [he]
    exact ((a.data.le_rho i.high).trans (w.rho_envelope ..)).trans
      (le_mul_of_one_le_left (w.envelope_pos a.data t _).le h₁)
  exact (a.each_one w i hg hq hm).trans (mul_le_mul_of_nonneg_left
    (w.envelope_mono _ a.pos.le (le_singleMaximum _ _ _ hn)) (zero_le_one.trans h₁))

theorem lower_sparse (ho : ∀ g, Sparse 1 g → ok g) :
    w.envelope (r-s) t (singleMaximum ω r w.P N) ≤
        singletonLower γ r s D*actualLambda ω r s N ok t ∧
    w.envelope (r-s) t (singleMaximum ω r w.P N) ≤
        singletonLower γ r s D*w.projection r s ok t := by
  obtain ⟨q,hn,hq⟩ := singleMaximum_attained ω r w.P N
  rw [hq]
  have hz := ho 0 (sparse_zero 1)
  rcases Nat.eq_zero_or_pos q with e|hp
  · rw [e,zero_envelope w a.data]
    have h₁ := (singletonLower_ge γ r s a.pick).1
    have h₂ := a.baseline w hz
    have h₃ := w.rho_projection a.data a.regime a.pos a.small ok
    exact ⟨h₂.trans (le_mul_of_one_le_left ((a.data.rho_pos N).le.trans h₂) h₁),
      h₃.trans (le_mul_of_one_le_left ((a.data.rho_pos N).le.trans h₃) h₁)⟩
  exact a.single_test w hz hp hn (ho _ (half_mode t hp).sparse)

theorem reduce_upper (ho : ok 0) {W : ℝ}
    (hu : actualLambda ω r s N ok t ≤ B*w.envelope (r-s) t W) :
    actualB ω r s N ok t ≤ 2*B*(t*w.envelope (r-s) t W) := by
  linarith only [(a.costs w ho).2.2,mul_le_mul_of_nonneg_left hu a.pos.le]

theorem lower_family (ho : ∀ g, Sparse 1 g → ok g) :
    t*w.envelope (r-s) t (singleMaximum ω r w.P N) ≤
        2*singletonLower γ r s D*actualJ ω r s N ok t := by
  have hu := (a.lower_sparse w ho).1
  have hv := (a.costs w (ho 0 (sparse_zero 1))).1
  have hc := zero_le_one.trans (singletonLower_ge γ r s a.pick).1
  linarith only [mul_le_mul_of_nonneg_left hu a.pos.le,mul_le_mul_of_nonneg_left hv hc]

end ArithmeticRegime
end KAM.II
