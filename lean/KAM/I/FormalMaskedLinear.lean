import KAM.I.FormalMaskModes

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

structure MaskedLinear {n : ℕ} (F : (Fin n → Modes ℂ) → Modes (Jet ℂ n)) : Prop where
  inactive : ∀ (S : Mask n) (i : Fin n), i ∉ S.labelset →
    ∀ f (x y : Modes ℂ),
      modeMask S (F (Function.update f i x))=modeMask S (F (Function.update f i y))
  add : ∀ (S : Mask n) (i : Fin n), i ∈ S.labelset →
    ∀ f (x y : Modes ℂ),
      modeMask S (F (Function.update f i (x+y))) =
        modeMask S (F (Function.update f i x))+modeMask S (F (Function.update f i y))
  smul : ∀ (S : Mask n) (i : Fin n), i ∈ S.labelset →
    ∀ f (a : ℂ) (x : Modes ℂ),
      modeMask S (F (Function.update f i (a • x)))=a • modeMask S (F (Function.update f i x))

theorem MaskedLinear.add_fun {F G : (Fin n → Modes ℂ) → Modes (Jet ℂ n)}
    (hf : MaskedLinear F) (hg : MaskedLinear G) :
    MaskedLinear (fun f => F f+G f) := by
  constructor
  · intro S i hi f x y
    simp only [map_add,hf.inactive S i hi f x y,hg.inactive S i hi f x y]
  · intro S i hi f x y
    simp only [map_add,hf.add S i hi,hg.add S i hi]
    abel
  · intro S i hi f a x
    simp only [map_add,hf.smul S i hi,hg.smul S i hi,smul_add]

theorem MaskedLinear.zero_fun (n : ℕ) : MaskedLinear (n := n) (fun _ => 0) := by
  constructor <;> intros <;> simp

theorem masked_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin n → Modes ℂ) → Modes (Jet ℂ n))
    (h : ∀ i ∈ s, MaskedLinear (F i)) : MaskedLinear (fun f => ∑ i ∈ s, F i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using MaskedLinear.zero_fun n
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self _ _)).add_fun (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem splitList_sum_eq {n : ℕ} {l : List (Mask n × Mask n)} (f g : Mask n × Mask n → Modes ℂ)
    (h : ∀ x ∈ l, f x=g x) : (l.map f).sum=(l.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

theorem splitList_sum_add {n : ℕ} (l : List (Mask n × Mask n))
    (f g : Mask n × Mask n → Modes ℂ) :
    (l.map (fun p => f p+g p)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons,List.sum_cons,ih]; abel

theorem splitList_sum_smul {n : ℕ} (l : List (Mask n × Mask n)) (a : ℂ)
    (f : Mask n × Mask n → Modes ℂ) :
    (l.map (fun p => a • f p)).sum=a • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons,List.sum_cons,ih,smul_add]

theorem MaskedLinear.mul_fun {F G : (Fin n → Modes ℂ) → Modes (Jet ℂ n)}
    (hf : MaskedLinear F) (hg : MaskedLinear G) :
    MaskedLinear (fun f => F f*G f) := by
  classical
  constructor
  · intro S i hi f x y
    simp only [modeMask_mul]
    apply splitList_sum_eq
    rintro ⟨T,V⟩ hp
    obtain ⟨_,he⟩ := S.split_labelset hp
    have hh : i ∉ T.labelset ∪ V.labelset := he.symm ▸ hi
    rw [hf.inactive T i (fun h => hh (Finset.mem_union_left _ h)),
      hg.inactive V i (fun h => hh (Finset.mem_union_right _ h))]
  · intro S i hi f x y
    simp only [modeMask_mul,← splitList_sum_add]
    apply splitList_sum_eq
    rintro ⟨T,V⟩ hp
    obtain ⟨hd,he⟩ := S.split_labelset hp
    have hh : i ∈ T.labelset ∪ V.labelset := he.symm ▸ hi
    change modeMask T (F (Function.update f i (x+y)))*
        modeMask V (G (Function.update f i (x+y))) = _
    rcases Finset.mem_union.mp hh with hT | hV
    · have hn : i ∉ V.labelset := fun h => Finset.disjoint_left.mp hd hT h
      rw [hf.add T i hT, hg.inactive V i hn f (x+y) x,add_mul]
      rw [hg.inactive V i hn f y x]
    · have hn : i ∉ T.labelset := fun h => Finset.disjoint_left.mp hd h hV
      rw [hg.add V i hV, hf.inactive T i hn f (x+y) x,mul_add]
      rw [hf.inactive T i hn f y x]
  · intro S i hi f a x
    simp only [modeMask_mul,← splitList_sum_smul]
    apply splitList_sum_eq
    rintro ⟨T,V⟩ hp
    obtain ⟨hd,he⟩ := S.split_labelset hp
    have hh : i ∈ T.labelset ∪ V.labelset := he.symm ▸ hi
    change modeMask T (F (Function.update f i (a • x)))*
        modeMask V (G (Function.update f i (a • x))) = _
    rcases Finset.mem_union.mp hh with hT | hV
    · have hn : i ∉ V.labelset := fun h => Finset.disjoint_left.mp hd hT h
      rw [hf.smul T i hT, hg.inactive V i hn f (a • x) x,smul_mul_assoc]
    · have hn : i ∉ T.labelset := fun h => Finset.disjoint_left.mp hd h hV
      rw [hg.smul V i hV, hf.inactive T i hn f (a • x) x,mul_smul_comm]

theorem modeMask_multiplier (S : Mask n) (p : ℤ → ℂ) (f : Modes (Jet ℂ n)) :
    modeMask S (multiplier (fun j => embedScalar n (p j)) f) =
      multiplier p (modeMask S f) := by
  apply AddMonoidAlgebra.coeff_injective
  ext j
  simp only [modeMask_coeff,multiplier_coeff,Mask.coefficient_scalar_mul]

theorem MaskedLinear.multiplier_fun {F : (Fin n → Modes ℂ) → Modes (Jet ℂ n)}
    (hf : MaskedLinear F) (p : ℤ → ℂ) :
    MaskedLinear (fun f => multiplier (fun j => embedScalar n (p j)) (F f)) := by
  constructor
  · intro S i hi f x y
    simp only [modeMask_multiplier,hf.inactive S i hi f x y]
  · intro S i hi f x y
    simp only [modeMask_multiplier,hf.add S i hi,map_add]
  · intro S i hi f a x
    simp only [modeMask_multiplier,hf.smul S i hi,map_smul]

end KAM.I.Coeff.Laurent
