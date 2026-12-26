import KAM.I.FormalRestriction
import KAM.I.FormalPicard

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem restrictLabels_wave_sum {R : Type*} [CommRing R] {n : ℕ} (S : Mask n)
    (ψ : Jet ℂ S.weight →+* R) (k : Fin n → ℤ) (F : ℤ → Modes R) :
    (∑ i : Fin n, AddMonoidAlgebra.single (k i) (ψ (restrictLabels S (label n i)))*F (k i)) =
      ∑ j : Fin S.weight, AddMonoidAlgebra.single (k (S.select j)) (ψ (label S.weight j))*
        F (k (S.select j)) := by
  induction S with
  | empty =>
    change (∑ i : Fin 0, _) = ∑ j : Fin 0, _
    simp only [Fin.sum_univ_zero]
  | @snoc n S b ih =>
    cases b with
    | false =>
      rw [Fin.sum_univ_castSucc]
      simp only [label_castSucc,restrictLabels_castSucc_false,restrictLabels_last_false,map_zero,
        AddMonoidAlgebra.single_zero,zero_mul,add_zero]
      change (∑ i : Fin n, _) = ∑ j : Fin S.weight,
        AddMonoidAlgebra.single (k (S.select j).castSucc) (ψ (label S.weight j))*F (k (S.select j).castSucc)
      exact ih ψ (fun i => k i.castSucc)
    | true =>
      change Jet ℂ (S.weight+1) →+* R at ψ
      change (∑ i : Fin (n+1), _) = ∑ j : Fin (S.weight+1),
        AddMonoidAlgebra.single (k ((S.snoc true).select j)) (ψ (label (S.weight+1) j))*
          F (k ((S.snoc true).select j))
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
      have hm (i : Fin S.weight) : (S.snoc true).select i.castSucc = (S.select i).castSucc :=
        Fin.lastCases_castSucc _
      have hl : (S.snoc true).select (Fin.last S.weight) = Fin.last n :=
        Fin.lastCases_last
      rw [hl]
      simp only [label_castSucc,restrictLabels_castSucc_true,restrictLabels_last_true]
      congr 1
      simp only [hm]
      exact ih (ψ.comp (liftLabel S.weight)) (fun i => k i.castSucc)
theorem restrictLabels_forceCompose {n : ℕ} (S : Mask n) (k : Fin n → ℤ)
    (a : ℂ) (N : ℕ) (u : Modes (Jet ℂ n)) :
    scalarMap (restrictLabels S) (forceCompose n k a N u) =
      forceCompose S.weight (k ∘ S.select) a N (scalarMap (restrictLabels S) u) := by
  unfold forceCompose compose
  rw [map_sum]
  let f (j : ℤ) : Modes (Jet ℂ S.weight) :=
    jetExp (expCoefficients (embedScalar S.weight) (a*(j : ℂ))) N (scalarMap (restrictLabels S) u)
  calc
    _ = ∑ i : Fin n, AddMonoidAlgebra.single (k i) (restrictLabels S (label n i))*f (k i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,wave,scalarMap_single,scalarMap_jetExp]
      congr 1
      exact congrArg (fun c => jetExp c N (scalarMap (restrictLabels S) u))
        (funext (fun _ => restrictLabels_embed S _))
    _ = _ := restrictLabels_wave_sum S (RingHom.id _) k f

theorem body_restrictLabels {n : ℕ} (S : Mask n) (x : Jet ℂ n) :
    bodyScalar S.weight (restrictLabels S x)=bodyScalar n x := by
  induction S with
  | empty => rfl
  | snoc S b ih =>
    cases b
    · exact ih (TrivSqZeroExt.fst x)
    · exact ih (TrivSqZeroExt.fst x)

theorem jetExp_stable_ge (c : ℕ → K) [CommRing K] (u : Modes K)
    {N : ℕ} (h : u^N=0) (p : ℕ) (hp : N≤p) : jetExp c p u = jetExp c N u := by
  induction p, hp using Nat.le_induction with
  | base => rfl
  | succ p hNp ih =>
    rw [jetExp_stable c p u (pow_eq_zero_of_le hNp h)]
    exact ih

/-- The masked projection of an actual solution is the actual response
to precisely the surviving labels. -/
noncomputable def FormalSolution.restrict {n : ℕ} {k : Fin n → ℤ} {z : ℂˣ} {a : ℂ}
    (u : FormalSolution z a n k) (S : Mask n) :
    FormalSolution z a S.weight (k ∘ S.select) := by
  let U := scalarMap (restrictLabels S) u.u
  have hb : body S.weight U=0 := by
    rw [← u.body_zero]
    apply AddMonoidAlgebra.coeff_injective
    ext j
    simp only [scalarMap_coeff,body_restrictLabels,U]
  have hm : mean U=0 := by
    rw [mean_apply,scalarMap_coeff, ← mean_apply, u.mean_zero, map_zero]
  have hn := body_zero_pow hb
  have he := congrArg (scalarMap (restrictLabels S)) u.exact_equation
  rw [scalarMap_delta, restrictLabels_forceCompose] at he
  have hχ : (scalarCharacter z n).map (restrictLabels S)=scalarCharacter z S.weight := by
    unfold scalarCharacter
    have hm' : (restrictLabels (R := ℂ) S).comp (embedScalar n) = embedScalar S.weight :=
      RingHom.ext (restrictLabels_embed S)
    exact congrArg ((unitCharacter z).map) hm'
  rw [hχ] at he
  refine ⟨U,hb,hm,hn,?_⟩
  rw [he]
  unfold forceCompose compose
  apply Finset.sum_congr rfl
  intro i _
  rw [jetExp_stable_ge _ _ hn _ (Nat.succ_le_succ S.weight_le)]

end KAM.I.Coeff.Laurent
