import KAM.I.FormalKernelReal

open scoped BigOperators
namespace KAM.I.Coeff

theorem Mask.split_labelset {n : ℕ} (S : Mask n) {T V : Mask n} (h : (T,V) ∈ S.splits) :
    Disjoint T.labelset V.labelset ∧ T.labelset ∪ V.labelset=S.labelset := by
  classical
  induction S with
  | empty =>
    have h' := List.mem_singleton.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    simp [labelset]
  | @snoc n S b ih =>
    have hmap {A B : Mask n} (h : (A,B) ∈ S.splits) :
        Disjoint (A.labelset.map Fin.castSuccEmb) (B.labelset.map Fin.castSuccEmb) ∧
          (A.labelset.map Fin.castSuccEmb) ∪ (B.labelset.map Fin.castSuccEmb) =
            S.labelset.map Fin.castSuccEmb := by
      obtain ⟨hd,hu⟩ := ih h
      refine ⟨?_,by rw [← Finset.map_union,hu]⟩
      apply Finset.disjoint_left.mpr
      intro x hA hB
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp hB
      have he := Fin.castSuccEmb.injective hji
      subst j
      exact Finset.disjoint_left.mp hd hi hj
    cases b with
    | false =>
      simp only [splits,List.mem_map] at h
      obtain ⟨⟨A,B⟩,h,he⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hmap h
    | true =>
      simp only [splits,List.mem_append,List.mem_map] at h
      rcases h with h | h <;> obtain ⟨⟨A,B⟩,h,he⟩ := h <;>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he <;> obtain ⟨hd,hu⟩ := hmap h
      · simp only [labelset,Bool.false_eq_true,if_false,if_true,Finset.disjoint_insert_right,
          last_not_mem_map,not_false_eq_true,hd,true_and,Finset.union_insert,hu]
      · simp only [labelset,Bool.false_eq_true,if_false,if_true,Finset.disjoint_insert_left,
          last_not_mem_map,not_false_eq_true,hd,true_and,Finset.insert_union,hu]

namespace Laurent

noncomputable def modeMask (S : Mask n) : Modes (Jet ℂ n) →+ Modes ℂ where
  toFun f := AddMonoidAlgebra.ofCoeff (f.coeff.mapRange (componentAddHom S) (map_zero _))
  map_zero' := by
    apply AddMonoidAlgebra.coeff_injective
    ext j
    exact map_zero (componentAddHom S)
  map_add' f g := by
    apply AddMonoidAlgebra.coeff_injective
    ext j
    exact map_add (componentAddHom S) _ _

theorem modeMask_coeff (S : Mask n) (f : Modes (Jet ℂ n)) (j : ℤ) :
    (modeMask S f).coeff j = S.coefficient (f.coeff j) := rfl

theorem modeMask_single (S : Mask n) (j : ℤ) (x : Jet ℂ n) :
    modeMask S (AddMonoidAlgebra.single j x)=AddMonoidAlgebra.single j (S.coefficient x) := by
  apply AddMonoidAlgebra.coeff_injective
  ext l
  rw [modeMask_coeff,AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single]
  by_cases h : l=j
  · subst l
    rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne h,Mask.coefficient_zero]

set_option maxHeartbeats 20000 in
theorem splitProduct_sum {n : ℕ} (S : Mask n) (x y : Jet ℂ n) :
    S.splitProduct x y =
      (S.splits.map (fun p => p.1.coefficient x*p.2.coefficient y)).sum := by
  induction S with
  | empty =>
    change x*y=x*y+0
    exact (add_zero _).symm
  | @snoc n S b ih =>
    let X : TrivSqZeroExt (Jet ℂ n) (Jet ℂ n) := x
    let Y : TrivSqZeroExt (Jet ℂ n) (Jet ℂ n) := y
    cases b with
    | false =>
      change S.splitProduct X.fst Y.fst=_
      rw [ih]
      simp only [Mask.splits,List.map_map]
      rfl
    | true =>
      change S.splitProduct X.fst Y.snd+S.splitProduct X.snd Y.fst=_
      rw [ih,ih]
      simp only [Mask.splits,List.map_append,List.sum_append,List.map_map]
      rfl

/-- The exact complementary-mask product formula at the whole Laurent
polynomial level, with no support-size or noncancellation premise. -/
theorem modeMask_mul (S : Mask n) (f g : Modes (Jet ℂ n)) :
    modeMask S (f*g) = (S.splits.map (fun p => modeMask p.1 f * modeMask p.2 g)).sum := by
  have hsum_add (l : List (Mask n × Mask n)) (u v : (Mask n × Mask n) → Modes ℂ) :
      (l.map (fun p => u p+v p)).sum=(l.map u).sum+(l.map v).sum := by
    induction l with
    | nil => simp
    | cons p l ih => simp only [List.map_cons,List.sum_cons,ih]; abel
  induction f using mode_induction with
  | zero => simp only [zero_mul,map_zero,List.map_const',List.sum_replicate,nsmul_zero]
  | add f g hf hg =>
    rw [add_mul,map_add,hf,hg]
    simp only [map_add,add_mul,hsum_add]
  | single i x =>
    induction g using mode_induction with
    | zero => simp only [mul_zero,map_zero,List.map_const',List.sum_replicate,nsmul_zero]
    | add f g hf hg =>
      rw [mul_add,map_add,hf,hg]
      simp only [map_add,mul_add,hsum_add]
    | single j y =>
      simp only [AddMonoidAlgebra.single_mul_single,modeMask_single,Mask.coefficient_mul,
        splitProduct_sum]
      induction S.splits with
      | nil => simp only [List.map_nil,List.sum_nil,AddMonoidAlgebra.single_zero]
      | cons p l ih =>
        simp only [List.map_cons,List.sum_cons,AddMonoidAlgebra.single_add,ih]

end Laurent
end KAM.I.Coeff
