import KAM.I.FormalPermutation
import KAM.I.FormalPicard

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem body_reindex {n : ℕ} (π : Fin n → Fin n) (x : Jet ℂ n) :
    bodyScalar n (reindex π x)=bodyScalar n x := by
  have hg {m : ℕ} (y : Jet ℂ m) (t : Fin m → Jet ℂ n)
      (ht : ∀ i, t i*t i=0) (h0 : ∀ i, bodyScalar n (t i)=0) :
      bodyScalar n (evaluateLabels (embedScalar n) m t ht y)=bodyScalar m y := by
    induction m with
    | zero => exact bodyScalar_embedScalar _ _
    | succ m ih =>
      let X : TrivSqZeroExt (Jet ℂ m) (Jet ℂ m) := y
      let u := evaluateLabels (embedScalar n) m (fun i => t i.castSucc) (fun i => ht i.castSucc)
      change bodyScalar n (u X.fst+t (Fin.last m)*u X.snd)=bodyScalar m X.fst
      rw [map_add,map_mul,h0,zero_mul,add_zero]
      exact ih X.fst _ _ (fun i => h0 _)
  exact hg x _ _ (fun i => label_body n (π i))

theorem reindex_forceCompose {n : ℕ} (π : Fin n ≃ Fin n) (k : Fin n → ℤ)
    (a : ℂ) (N : ℕ) (u : Modes (Jet ℂ n)) :
    scalarMap (reindex π) (forceCompose n k a N u) =
      forceCompose n (k ∘ π.symm) a N (scalarMap (reindex π) u) := by
  unfold forceCompose compose
  rw [map_sum]
  let f := fun i : Fin n => wave n (k ∘ π.symm) i *
    jetExp (expCoefficients (embedScalar n) (a*((k ∘ π.symm) i : ℂ))) N (scalarMap (reindex π) u)
  calc
    _ = ∑ i : Fin n, f (π i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [f,Function.comp_apply]
      rw [Equiv.symm_apply_apply,map_mul,wave,wave,scalarMap_single,reindex_label,scalarMap_jetExp]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
      congr 1
      exact congrArg (fun c => jetExp c N (scalarMap (reindex π) u))
        (funext (fun _ => reindex_embed π _))
    _ = _ := π.sum_comp f

/-- Relabel the same exact solution. The order and its Taylor normalization
are preserved. -/
noncomputable def FormalSolution.permute {n : ℕ} {k : Fin n → ℤ} {z : ℂˣ} {a : ℂ}
    (u : FormalSolution z a n k) (π : Fin n ≃ Fin n) :
    FormalSolution z a n (k ∘ π.symm) := by
  let U := scalarMap (reindex π) u.u
  have hb : body n U=0 := by
    rw [← u.body_zero]
    apply AddMonoidAlgebra.coeff_injective
    ext j
    simp only [scalarMap_coeff,body_reindex,U]
  have hm : mean U=0 := by
    rw [mean_apply,scalarMap_coeff, ← mean_apply, u.mean_zero, map_zero]
  have hn : U^(n+1)=0 := by rw [← map_pow,u.nilpotent_order,map_zero]
  have he := congrArg (scalarMap (reindex π)) u.exact_equation
  rw [scalarMap_delta, reindex_forceCompose] at he
  have hχ : (scalarCharacter z n).map (reindex π)=scalarCharacter z n := by
    unfold scalarCharacter
    have hm' : (reindex π).comp (embedScalar n) = embedScalar n := RingHom.ext (reindex_embed π)
    exact congrArg ((unitCharacter z).map) hm'
  rw [hχ] at he
  exact ⟨U,hb,hm,hn,he⟩

theorem FormalSolution.permute_top {n : ℕ} {k : Fin n → ℤ} {z : ℂˣ} {a : ℂ}
    (u : FormalSolution z a n k) (π : Fin n ≃ Fin n) (j : ℤ) :
    (Mask.all n).coefficient ((u.permute π).u.coeff j)=(Mask.all n).coefficient (u.u.coeff j) := by
  change (Mask.all n).coefficient ((scalarMap (reindex π) u.u).coeff j)=_
  rw [scalarMap_coeff,reindex_top]

end KAM.I.Coeff.Laurent
