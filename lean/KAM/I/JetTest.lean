import KAM.I.JetPhysical
import KAM.I.JetNonresonance
import KAM.I.WienerProject

/-! Canonical finite test coefficients at every order and a nonzero real
direction for the constant-term test. -/
noncomputable section
namespace KAM.I.Jet
open Strip Grid
open Wiener (X indices proj)

theorem symmetric_indices (N : ℕ) : ∀ k ∈ indices N, -k ∈ indices N := by
  simp

theorem proj_support (r : ℝ) (N : ℕ) (f : X) : Supported (indices N) (unpack r (proj N f)) := by
  intro i hi
  change Wiener.coeff (Wiener.weight r) (proj N f) i = 0
  simp only [Wiener.mem_indices] at hi
  rw [Wiener.coeff_proj,if_neg hi]

theorem direction (r : ℝ) (hr : 0 ≤ r) :
    ∃ f : X, f ≠ 0 ∧ Supported (indices 1) (unpack r f) := by
  let a := spike 1 1 + spike (-1) 1
  have hm : Mem 1 a := ((mem_spike 1 1 1).add (mem_spike 1 (-1) 1)).1
  have hre : RealSeq a := by
    intro i
    by_cases hi : i = 1
    · subst i; norm_num [a,spike]
    by_cases hj : i = -1
    · subst i; norm_num [a,spike]
    simp [a,spike,neg_eq_iff_eq_neg,hi,hj]
  obtain ⟨f,hf⟩ := pack_real hr hm hre (by norm_num [a,spike])
  refine ⟨f,?_,?_⟩
  · intro h
    subst f
    have he := congrFun hf 1
    norm_num [a,spike] at he
  · intro i hi
    rw [hf]
    simp [a,spike,show i ≠ 1 by intro e; subst i; simp at hi,
      show i ≠ -1 by intro e; subst i; simp at hi]

theorem composition_zero (T : Finset ℤ) (a : Coeffs) (n j : ℕ) :
    composition T 0 a n j = 0 := by
  rw [composition,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  funext i
  simp [waveCoeff,spike_conv]

theorem iterate_zero_input (ω : ℝ) (T : Finset ℤ) (n m j : ℕ) :
    iterate ω T 0 n m j = 0 := by
  cases m with
  | zero => rfl
  | succ m => cases j <;> simp only [iterate,update,composition_zero,map_zero]

theorem formal_pack (ω r s : ℝ) (hs : 0 ≤ s) (f : X) (N n : ℕ) :
    ∃ p : ℕ → X, ∀ j, unpack s (p j) = formal ω (indices N) (unpack r f) n j := by
  have hp (j : ℕ) : ∃ y : X, unpack s y = formal ω (indices N) (unpack r f) n j :=
    pack_real hs (iterate_finite ω (indices N) (unpack r f) n n j |>.mem 1)
      (iterate_real ω (unpack_real r f).2 (symmetric_indices N) n n j)
      (iterate_zero ω _ _ _ _ _)
  choose p h using hp
  exact ⟨p,h⟩

theorem identify_formal {ω r s : ℝ} {n N : ℕ} (hω : Irrational ω) (hn : 1 ≤ n)
    (hr : 0 ≤ r) (hs : 0 ≤ s) {P : X → X}
    {A : (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => X) X}
    (hp : ∀ x, P x = ∑ j ∈ Finset.range (n+1), A j (fun _ => x))
    (hpeano : Peano n (Pair ω r s) P)
    {f : X} (hne : f ≠ 0) (hf : Supported (indices N) (unpack r f))
    (j : ℕ) (hj : j ≤ n) :
    unpack s (diag A f j) = formal ω (indices N) (unpack r f) n j := by
  obtain ⟨p,hp'⟩ := formal_pack ω r s hs f N n
  have hrec : Recurrence ω (indices N) (unpack r f) n (fun j => unpack s (p j)) := by
    rw [funext hp']
    exact formal_recurrence (divisor_ne_zero hω) _ _ _
  have hmem (j) (_ : j ≤ n) : Mem 3 (unpack s (p j)) := by
    rw [hp']
    exact (iterate_finite _ _ _ _ _ _).mem _
  rw [← necessity hn hr hp hpeano hne hf hmem hrec j hj,hp']

end KAM.I.Jet
