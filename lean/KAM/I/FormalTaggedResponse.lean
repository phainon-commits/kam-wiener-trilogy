import KAM.I.FormalFinitePicard
import KAM.I.FormalMaskedLinear

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem modeMask_scalar_active {n : ℕ} (S : Mask n) (i : Fin n) (hi : i ∈ S.labelset) (a : ℂ) :
    modeMask S (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (embedScalar n a))=0 := by
  rw [scalar_single,modeMask_single,S.coefficient_embed]
  have hS : S.weight ≠ 0 := by
    rw [← S.labelset_card]
    exact Finset.card_ne_zero.mpr ⟨i,hi⟩
  rw [if_neg hS,AddMonoidAlgebra.single_zero]

theorem masked_constant_scalar (n : ℕ) (a : ℂ) :
    MaskedLinear (n := n) (fun _ => algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (embedScalar n a)) := by
  constructor
  · intros
    rfl
  · intro S i hi f x y
    simp only [modeMask_scalar_active S i hi,add_zero]
  · intro S i hi f c x
    simp only [modeMask_scalar_active S i hi,smul_zero]

theorem MaskedLinear.pow_fun {F : (Fin n → Modes ℂ) → Modes (Jet ℂ n)}
    (hf : MaskedLinear F) (p : ℕ) : MaskedLinear (fun f => F f ^ p) := by
  induction p with
  | zero => simpa only [pow_zero,map_one] using masked_constant_scalar n 1
  | succ p ih =>
    simpa only [pow_succ] using ih.mul_fun hf

theorem MaskedLinear.exp_fun {F : (Fin n → Modes ℂ) → Modes (Jet ℂ n)}
    (hf : MaskedLinear F) (μ : ℂ) (d : ℕ) :
    MaskedLinear (fun f => jetExp (expCoefficients (embedScalar n) μ) d (F f)) := by
  unfold jetExp expCoefficients
  exact masked_sum _ _ (fun p _ => (masked_constant_scalar n _).mul_fun (hf.pow_fun p))

theorem modeMask_tag (S : Mask n) (i : Fin n) (q : ℤ) (α : ℂ) :
    modeMask S (AddMonoidAlgebra.single q (label n i*embedScalar n α)) =
      if S.labelset={i} then AddMonoidAlgebra.single q α else 0 := by
  classical
  obtain ⟨T,hT⟩ := Mask.labelset_surjective ({i} : Finset (Fin n))
  have he : label n i*embedScalar n α=T.basisMask α := by
    rw [Mask.basisMask,hT,Finset.prod_singleton,mul_comm]
  rw [he,modeMask_single,Mask.coefficient_basisMask,hT]
  split_ifs <;> simp only [AddMonoidAlgebra.single_zero]

theorem masked_tag (n : ℕ) (i : Fin n) (q : ℤ) :
    MaskedLinear (fun f => AddMonoidAlgebra.single q (label n i*embedScalar n ((f i).coeff q))) := by
  classical
  constructor
  · intro S j hj f x y
    simp only [modeMask_tag]
    split_ifs with h
    · have hji : j≠i := by intro h'; subst j; exact hj (h ▸ Finset.mem_singleton_self i)
      rw [Function.update_of_ne hji.symm,Function.update_of_ne hji.symm]
    · rfl
  · intro S j hj f x y
    simp only [modeMask_tag]
    split_ifs with h
    · have he : j=i := Finset.mem_singleton.mp (h ▸ hj)
      subst j
      rw [Function.update_self,Function.update_self,Function.update_self,AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply,AddMonoidAlgebra.single_add]
    · rw [zero_add]
  · intro S j hj f c x
    simp only [modeMask_tag]
    split_ifs with h
    · have he : j=i := Finset.mem_singleton.mp (h ▸ hj)
      subst j
      rw [Function.update_self,Function.update_self,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,
        ← AddMonoidAlgebra.smul_single]
    · rw [smul_zero]

noncomputable def taggedForce (f : Fin n → Modes ℂ) (q : ℤ) : Jet ℂ n :=
  ∑ i : Fin n, label n i * embedScalar n ((f i).coeff q)

theorem masked_tagged_force (n : ℕ) (q : ℤ) :
    MaskedLinear (fun f => AddMonoidAlgebra.single q (taggedForce (n := n) f q)) := by
  have h (f : Fin n → Modes ℂ) : AddMonoidAlgebra.single q (taggedForce f q) =
      ∑ i : Fin n, AddMonoidAlgebra.single q (label n i*embedScalar n ((f i).coeff q)) := by
    unfold taggedForce
    exact map_sum (AddMonoidAlgebra.lsingle (R := Jet ℂ n) q) _ _
  simpa only [h] using masked_sum Finset.univ _ (fun i _ => masked_tag n i q)

noncomputable def taggedIterate (z : ℂˣ) (a : ℂ) (F : Finset ℤ)
    (f : Fin n → Modes ℂ) (p : ℕ) : Modes (Jet ℂ n) :=
  (finitePicard z a F (taggedForce f))^[p] 0

theorem masked_tagged_iterate (z : ℂˣ) (a : ℂ) (F : Finset ℤ) (n p : ℕ) :
    MaskedLinear (fun f : Fin n → Modes ℂ => taggedIterate z a F f p) := by
  induction p with
  | zero => exact MaskedLinear.zero_fun n
  | succ p ih =>
    simp only [taggedIterate,Function.iterate_succ_apply',finitePicard]
    exact (masked_sum F _ (fun q _ =>
      (masked_tagged_force n q).mul_fun (ih.exp_fun _ _))).multiplier_fun _

private def taggedFinDecEq (n : ℕ) : DecidableEq (Fin n) := inferInstance

noncomputable def taggedResponse (z : ℂˣ) (a : ℂ) (F : Finset ℤ) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => Modes ℂ) (Modes ℂ) where
  toFun f := modeMask (Mask.all n) (taggedIterate z a F f (n+1))
  map_update_add' := by
    intro hdec f i x y
    rw [Subsingleton.elim hdec (taggedFinDecEq n)]
    exact (masked_tagged_iterate z a F n (n+1)).add (Mask.all n) i
      (by rw [Mask.labelset_all]; exact Finset.mem_univ _) f x y
  map_update_smul' := by
    intro hdec f i c x
    rw [Subsingleton.elim hdec (taggedFinDecEq n)]
    exact (masked_tagged_iterate z a F n (n+1)).smul (Mask.all n) i
      (by rw [Mask.labelset_all]; exact Finset.mem_univ _) f c x

end KAM.I.Coeff.Laurent
