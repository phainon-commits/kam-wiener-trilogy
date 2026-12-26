import KAM.I.FormalRestriction
import KAM.I.FormalReindex

open scoped BigOperators
namespace KAM.I.Coeff
namespace Mask

def labelset : {n : ℕ} → Mask n → Finset (Fin n)
  | _, .empty => ∅
  | n+1, .snoc S b =>
    let A := S.labelset.map Fin.castSuccEmb
    if b then insert (Fin.last n) A else A

theorem last_not_mem_map (A : Finset (Fin n)) : Fin.last n ∉ A.map Fin.castSuccEmb := by
  rw [Finset.mem_map]
  rintro ⟨i,_,hi⟩
  exact Fin.castSucc_ne_last i hi

theorem labelset_card {n : ℕ} (S : Mask n) : S.labelset.card=S.weight := by
  induction S with
  | empty => rfl
  | snoc S b ih =>
    cases b
    · simpa only [labelset,Bool.false_eq_true,if_false,Finset.card_map,weight,add_zero] using ih
    · simp only [labelset,if_true,weight,Finset.card_insert_of_notMem (last_not_mem_map _),
        Finset.card_map,ih]

theorem labelset_injective {n : ℕ} : Function.Injective (@labelset n) := by
  induction n with
  | zero =>
    intro S T _
    cases S
    cases T
    rfl
  | succ n ih =>
    intro S T h
    cases S with
    | snoc S b =>
      cases T with
      | snoc T c =>
        have hm : b=c := by
          have hp : (Fin.last n ∈ (S.snoc b).labelset) ↔
              Fin.last n ∈ (T.snoc c).labelset := iff_of_eq (congrArg (fun s => Fin.last n ∈ s) h)
          cases b with
          | false =>
            cases c with
            | false => rfl
            | true => exact False.elim (last_not_mem_map S.labelset (hp.mpr (Finset.mem_insert_self _ _)))
          | true =>
            cases c with
            | false => exact False.elim (last_not_mem_map T.labelset (hp.mp (Finset.mem_insert_self _ _)))
            | true => rfl
        subst c
        congr 1
        apply ih
        apply Finset.map_injective Fin.castSuccEmb
        cases b with
        | false => exact h
        | true =>
          have he := congrArg (fun s : Finset (Fin (n+1)) => s.erase (Fin.last n)) h
          simpa only [labelset,if_true,Finset.erase_insert (last_not_mem_map _)] using he

theorem labelset_all (n : ℕ) : (all n).labelset=Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [labelset_card, Fintype.card_fin]
  induction n with
  | zero => rfl
  | succ n ih =>
    change (all n).weight+1=n+1
    exact congrArg (·+1) ih

/-- Coefficient precisely on the basis monomial formed by these labels. -/
noncomputable def basisMask {n : ℕ} (S : Mask n) (x : ℂ) : Jet ℂ n :=
  Laurent.embedScalar n x * ∏ i ∈ S.labelset, Laurent.label n i

theorem basisMask_false (S : Mask n) (x : ℂ) :
    (S.snoc false).basisMask x = Laurent.liftLabel n (S.basisMask x) := by
  unfold basisMask
  rw [map_mul,Laurent.embedScalar_liftLabel,map_prod]
  simp only [labelset,Bool.false_eq_true,if_false,Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl
  exact fun i _ => Laurent.label_castSucc n i

theorem basisMask_true (S : Mask n) (x : ℂ) :
    (S.snoc true).basisMask x = TrivSqZeroExt.inr (S.basisMask x) := by
  unfold basisMask
  rw [show (S.snoc true).labelset = insert (Fin.last n) (S.labelset.map Fin.castSuccEmb) by rfl,
    Finset.prod_insert (last_not_mem_map _),Finset.prod_map]
  have he : (∏ i ∈ S.labelset, Laurent.label (n+1) (Fin.castSuccEmb i)) =
      Laurent.liftLabel n (∏ i ∈ S.labelset, Laurent.label n i) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    exact fun i _ => Laurent.label_castSucc n i
  rw [he,← Laurent.embedScalar_liftLabel,mul_left_comm,← map_mul,Laurent.label_last]
  change (TrivSqZeroExt.inr 1 : TrivSqZeroExt (Jet ℂ n) (Jet ℂ n))*TrivSqZeroExt.inl (S.basisMask x)=_
  apply TrivSqZeroExt.ext
  · change (0 : Jet ℂ n) * S.basisMask x = 0
    exact zero_mul _
  · change (0 : Jet ℂ n)*0+1*S.basisMask x = S.basisMask x
    rw [zero_mul,zero_add,one_mul]

set_option maxHeartbeats 20000 in
theorem coefficient_basisMask {n : ℕ} (S T : Mask n) (x : ℂ) :
    T.coefficient (S.basisMask x)=if T.labelset=S.labelset then x else 0 := by
  classical
  have hSame : T.labelset=S.labelset ↔ T=S := labelset_injective.eq_iff
  rw [if_congr hSame rfl rfl]
  clear hSame
  induction n with
  | zero =>
    cases S
    cases T
    rw [if_pos rfl]
    change (Laurent.embedScalar 0 x) * (∏ i ∈ (∅ : Finset (Fin 0)), Laurent.label 0 i) = Laurent.embedScalar 0 x
    rw [Finset.prod_empty,mul_one]
  | succ n ih =>
    cases S with
    | snoc S b =>
      cases T with
      | snoc T c =>
        cases b <;> cases c
        · rw [basisMask_false]
          change T.coefficient (S.basisMask x)=_
          rw [ih]
          simp only [Mask.snoc.injEq,and_true]
        · rw [basisMask_false]
          change T.coefficient (0 : Jet ℂ n)=_
          exact (T.coefficient_zero).trans (if_neg (by intro h; cases h)).symm
        · rw [basisMask_true]
          change T.coefficient (0 : Jet ℂ n)=_
          exact (T.coefficient_zero).trans (if_neg (by intro h; cases h)).symm
        · rw [basisMask_true]
          change T.coefficient (S.basisMask x)=_
          rw [ih]
          simp only [Mask.snoc.injEq,and_true]

end Mask
end KAM.I.Coeff
