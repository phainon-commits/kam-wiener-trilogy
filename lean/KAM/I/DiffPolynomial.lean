import KAM.I.Diff

/-! Diagonals of arbitrary continuous multilinear forms, including constants. -/
namespace KAM.I.Grid

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Finite sums of homogeneous continuous polynomials of degrees 0 through m. -/
def DegreeLE (m : ℕ) (P : X → Y) : Prop :=
  ∃ F : (d : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin d => X) Y,
    ∀ x, P x = ∑ d ∈ Finset.range (m+1), F d (fun _ => x)

theorem diag_expand {d : ℕ} (F : MultilinearMap ℝ (fun _ : Fin d => X) Y)
    (a b : X) (x : ℝ) :
    F (fun _ => x • a + b) =
      ∑ s : Finset (Fin d), x ^ s.card • F (s.piecewise (fun _ => a) (fun _ => b)) := by
  rw [show (fun _ : Fin d => x • a + b) =
    (fun _ => x • a) + (fun _ => b) from rfl, F.map_add_univ]
  refine Finset.sum_congr rfl ?_
  intro s _
  let v : Fin d → X := s.piecewise (fun _ => a) (fun _ => b)
  have he : s.piecewise (fun _ => x • a) (fun _ => b) =
      s.piecewise (fun i => x • v i) v := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi, v]
  rw [he, F.map_piecewise_smul (fun _ => x) v s, Finset.prod_const]

theorem diag_cancel {d m : ℕ} (hd : d ≤ m)
    (F : MultilinearMap ℝ (fun _ : Fin d => X) Y) (a b c : X) (h x : ℝ) :
    diff h m (fun z => F (fun _ => z • a + b)) x =
      diff h m (fun z => F (fun _ => z • a + c)) x := by
  simp_rw [diag_expand]
  rw [diff_sum _ (fun s : Finset (Fin d) => fun z : ℝ =>
    z ^ s.card • F (s.piecewise (fun _ => a) (fun _ => b))),
    diff_sum _ (fun s : Finset (Fin d) => fun z : ℝ =>
    z ^ s.card • F (s.piecewise (fun _ => a) (fun _ => c)))]
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases hs : s = Finset.univ
  · subst s
    have hh : ∀ v : X, (Finset.univ : Finset (Fin d)).piecewise (fun _ => a) (fun _ => v) =
        (fun _ => a) := by
      intro v
      funext j
      simp
    rw [hh, hh]
  · have hlt : s.card < m := by
      have ht := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
      simp only [Finset.card_univ, Fintype.card_fin] at ht
      exact lt_of_lt_of_le ht hd
    rw [diff_smul h m (fun z => z^s.card), diff_smul h m (fun z => z^s.card),
        diff_pow_lt h hlt, zero_smul, zero_smul]

/-- A single difference in the transverse direction, followed by m equal differences. -/
def mixed (m : ℕ) (a b : X) (h : ℝ) (F : X → Y) : Y :=
  diff h m (fun z => F (z • a + b) - F (z • a)) 0

theorem DegreeLE.mixed_eq_zero {P : X → Y} {m : ℕ} (hp : DegreeLE m P)
    (a b : X) (h : ℝ) : mixed m a b h P = 0 := by
  rcases hp with ⟨F, hF⟩
  unfold mixed
  rw [diff_sub]
  simp_rw [hF]
  rw [diff_sum _ (fun d => fun z : ℝ => F d (fun _ => z • a + b)),
    diff_sum _ (fun d => fun z : ℝ => F d (fun _ => z • a))]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdm : d ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  simpa using diag_cancel hdm (F d).toMultilinearMap a b 0 h 0

/-- Uniform control of all residuals on the real grid, without attainment assumptions. -/
theorem mixed_le {P : X → Y} {m : ℕ} (hp : DegreeLE m P)
    (a b : X) (h : ℝ) (F : X → Y) (M : ℝ)
    (h0 : ∀ j : ℕ, j ≤ m → ‖F ((j*h) • a) - P ((j*h) • a)‖ ≤ M)
    (h1 : ∀ j : ℕ, j ≤ m →
      ‖F ((j*h) • a+b) - P ((j*h) • a+b)‖ ≤ M) :
    ‖mixed m a b h F‖ ≤ 2^(m+1) * M := by
  have hh := hp.mixed_eq_zero a b h
  rw [← sub_zero (mixed m a b h F), ← hh]
  unfold mixed
  rw [← diff_sub]
  have hnorm : ∀ j : ℕ, j ≤ m →
      ‖F ((0+j*h) • a+b) - F ((0+j*h) • a) -
       (P ((0+j*h) • a+b) - P ((0+j*h) • a))‖ ≤ 2*M := by
    intro j hj
    rw [zero_add, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [h0 j hj, h1 j hj])
  rw [pow_succ, mul_assoc]
  exact diff_norm h m _ 0 _ hnorm

end KAM.I.Grid
