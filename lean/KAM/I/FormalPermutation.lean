import KAM.I.FormalBasis

open scoped BigOperators
namespace KAM.I.Coeff
namespace Mask

def emptyEquiv : Unit ≃ Mask 0 where
  toFun _ := .empty
  invFun _ := ()
  left_inv x := by cases x; rfl
  right_inv S := by cases S; rfl

def snocEquiv (n : ℕ) : Mask n × Bool ≃ Mask (n+1) where
  toFun x := .snoc x.1 x.2
  invFun S := match S with
    | .snoc T b => (T,b)
  left_inv x := by cases x; rfl
  right_inv S := by cases S; rfl

instance finiteMask : (n : ℕ) → Fintype (Mask n)
  | 0 => Fintype.ofEquiv Unit emptyEquiv
  | n+1 =>
    letI := finiteMask n
    Fintype.ofEquiv _ (snocEquiv n)

theorem labelset_surjective {n : ℕ} : Function.Surjective (@labelset n) := by
  classical
  induction n with
  | zero =>
    intro A
    exact ⟨.empty, Finset.eq_empty_iff_forall_notMem.mpr (fun i => Fin.elim0 i) |>.symm⟩
  | succ n ih =>
    intro A
    obtain ⟨S,hS⟩ := ih (Finset.univ.filter (fun i : Fin n => i.castSucc ∈ A))
    refine ⟨.snoc S (decide (Fin.last n ∈ A)), ?_⟩
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · by_cases hh : (Fin.last n) ∈ A <;> simp [labelset,hh]
    · have hm : i.castSucc ∈ S.labelset.map Fin.castSuccEmb ↔ i.castSucc ∈ A := by
        rw [hS]
        simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨j,hj,hji⟩
          rw [← hji]
          exact hj
        · intro h
          exact ⟨i,h,rfl⟩
      by_cases hh : Fin.last n ∈ A
      · simpa [labelset,hh,Fin.castSucc_ne_last i] using hm
      · simpa [labelset,hh] using hm

end Mask
namespace Laurent

/-- Finite labelled coordinates really are a basis of the scalar jet
ring as a complex vector space. -/
theorem sum_basisMask {n : ℕ} (x : Jet ℂ n) :
    (∑ S : Mask n, S.basisMask (S.coefficient x)) = x := by
  classical
  apply Mask.coefficients_injective n
  intro T
  have hh (S : Mask n) :
      T.coefficient (S.basisMask (S.coefficient x)) =
        if T=S then S.coefficient x else 0 := by
    rw [Mask.coefficient_basisMask]
    exact if_congr Mask.labelset_injective.eq_iff rfl rfl
  change componentAddHom T _ = _
  rw [map_sum]
  simp only [componentAddHom_apply,hh]
  classical
  rw [Finset.sum_eq_single T]
  · simp
  · intro S _ h
    simp [Ne.symm h]
  · simp

theorem reindex_basisMask {n : ℕ} (π : Fin n ≃ Fin n) (S T : Mask n)
    (h : T.labelset=S.labelset.map π.toEmbedding) (x : ℂ) :
    reindex π (S.basisMask x)=T.basisMask x := by
  simp only [Mask.basisMask,map_mul,map_prod,reindex_embed,reindex_label,h,Finset.prod_map]
  rfl

/-- Permuting labels preserves the coefficient of their full product. -/
theorem reindex_top {n : ℕ} (π : Fin n ≃ Fin n) (x : Jet ℂ n) :
    (Mask.all n).coefficient (reindex π x) = (Mask.all n).coefficient x := by
  classical
  have hterm (S : Mask n) (a : ℂ) :
      (Mask.all n).coefficient (reindex π (S.basisMask a)) =
        (Mask.all n).coefficient (S.basisMask a) := by
    obtain ⟨T,hT⟩ := Mask.labelset_surjective (S.labelset.map π.toEmbedding)
    rw [reindex_basisMask π S T hT,Mask.coefficient_basisMask,Mask.coefficient_basisMask]
    have hcard : T.labelset.card=S.labelset.card := by rw [hT,Finset.card_map]
    have he : (Mask.all n).labelset=T.labelset ↔ (Mask.all n).labelset=S.labelset := by
      rw [Mask.labelset_all]
      constructor
      · intro h
        symm
        apply Finset.eq_univ_of_card
        rw [← hcard,← h,Finset.card_univ,Fintype.card_fin]
      · intro h
        symm
        apply Finset.eq_univ_of_card
        rw [hcard,← h,Finset.card_univ,Fintype.card_fin]
    exact if_congr he rfl rfl
  rw [← sum_basisMask x,map_sum]
  change componentAddHom (Mask.all n) _ = componentAddHom (Mask.all n) _
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl (fun S _ => hterm S _)

end Laurent
end KAM.I.Coeff
