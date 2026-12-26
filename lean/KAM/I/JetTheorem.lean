import KAM.I.JetTest

/-! Paper I, necessity for any polynomial jet. The response relation here
is tested only at nonzero forces having a strip-analytic normalized lift. -/
namespace KAM.I.Jet
open Strip Grid Filter Topology
open Wiener (X indices proj)

abbrev Forms := (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin j => X) X

def Extends (ω r s : ℝ) (j : ℕ) (Q : X → X) : Prop :=
  ∀ N f, Supported (indices N) (unpack r f) →
    unpack s (Q f) = formal ω (indices N) (unpack r f) j j

theorem extension_unique {ω r s : ℝ} {j : ℕ} {Q T : X → X}
    (hQ : Continuous Q) (hT : Continuous T) (q : Extends ω r s j Q) (p : Extends ω r s j T) :
    Q = T := by
  funext x
  have he (N : ℕ) : Q (proj N x) = T (proj N x) := by
    apply unpack_inj s
    rw [q N _ (proj_support _ _ _),p N _ (proj_support _ _ _)]
  exact tendsto_nhds_unique ((hQ.tendsto x).comp (Wiener.tendsto_proj x))
    (((hT.tendsto x).comp (Wiener.tendsto_proj x)).congr' (Eventually.of_forall fun N => (he N).symm))

theorem diag_bound (A : Forms) (j : ℕ) (x : X) :
    ‖diag A x j‖ ≤ ‖A j‖*‖x‖^j := by
  apply ((A j).le_opNorm _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,le_refl]

theorem diag_continuous (A : Forms) (j : ℕ) : Continuous (fun x => diag A x j) :=
  (A j).cont.comp (continuous_pi fun _ => continuous_id)

theorem diag_zero (A : Forms) (j : ℕ) (hj : 0 < j) : diag A 0 j = 0 := by
  let : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  exact (A j).map_zero

theorem diag_constant (A : Forms) (x y : X) : diag A x 0 = diag A y 0 := by
  unfold diag
  exact congrArg (A 0) (funext fun i => Fin.elim0 i)

/-- No Diophantine bound and no existence theorem on an entire ball are needed. -/
theorem prop_jet {ω r s : ℝ} {n : ℕ} (hω : Irrational ω) (hn : 1 ≤ n)
    (hr : 0 ≤ r) (hs : 0 ≤ s) {P : X → X} (hp : DegreeLE n P)
    (hpeano : Peano n (Pair ω r s) P) :
    P 0 = 0 ∧ ∃ A : Forms, (∀ x, P x = ∑ j ∈ Finset.range (n+1), diag A x j) ∧
      (∀ x, diag A x 0 = 0) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ n →
        Extends ω r s j (fun x => diag A x j) ∧ Continuous (fun x => diag A x j) ∧
        (∀ x, ‖diag A x j‖ ≤ ‖A j‖*‖x‖^j) ∧
        ∀ Q, Continuous Q → Extends ω r s j Q → Q = (fun x => diag A x j) := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨f,hf,hf'⟩ := direction r hr
  have hz (x : X) : diag A x 0 = 0 := by
    rw [diag_constant A x f]
    apply unpack_inj s
    rw [identify_formal hω hn hr hs hA hpeano hf hf' 0 (Nat.zero_le _),map_zero]
    exact (formal_recurrence (divisor_ne_zero hω) _ _ _).zero
  refine ⟨?_,A,hA,hz,?_⟩
  · rw [hA]
    apply Finset.sum_eq_zero
    intro j _
    cases j with
    | zero => exact hz 0
    | succ j => exact diag_zero A _ (by omega)
  intro j hj hj'
  have he : Extends ω r s j (fun x => diag A x j) := by
    intro N g hg
    change unpack s (diag A g j) = _
    by_cases hg' : g = 0
    · subst g
      rw [diag_zero A j hj,map_zero,map_zero,formal,iterate_zero_input]
    rw [identify_formal hω hn hr hs hA hpeano hg' hg j hj']
    exact recurrence_unique hω (formal_recurrence (divisor_ne_zero hω) _ _ n)
      (formal_recurrence (divisor_ne_zero hω) _ _ j)
      (iterate_zero _ _ _ _ _) (iterate_zero _ _ _ _ _) j hj' le_rfl
  exact ⟨he,diag_continuous A j,diag_bound A j,
    fun Q hQ hq => extension_unique hQ (diag_continuous A j) hq he⟩

end KAM.I.Jet
