import KAM.I.CoeffJet
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace KAM.I.Coeff

inductive Mask : ℕ → Type
  | empty : Mask 0
  | snoc : Mask n → Bool → Mask (n+1)

namespace Mask

def coefficient {R : Type*} : {n : ℕ} → Mask n → Jet R n → R
  | 0, .empty, a => a
  | _+1, .snoc S b, a =>
    S.coefficient (if b then TrivSqZeroExt.snd a else TrivSqZeroExt.fst a)

def weight : {n : ℕ} → Mask n → ℕ
  | _, .empty => 0
  | _, .snoc S b => S.weight + (if b then 1 else 0)

/-- The list distributes each selected label to exactly one factor. -/
def splits : {n : ℕ} → Mask n → List (Mask n × Mask n)
  | _, .empty => [(.empty,.empty)]
  | _, .snoc S false =>
    S.splits.map (fun (T,V) => (.snoc T false,.snoc V false))
  | _, .snoc S true =>
    S.splits.map (fun (T,V) => (.snoc T false,.snoc V true)) ++
    S.splits.map (fun (T,V) => (.snoc T true,.snoc V false))

theorem weight_split {n : ℕ} (S : Mask n) {T V : Mask n}
    (h : (T,V) ∈ S.splits) : T.weight+V.weight=S.weight := by
  induction S with
  | empty =>
    simp only [splits,List.mem_singleton] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  | @snoc n S b ih =>
    cases b with
    | false =>
      simp only [splits,List.mem_map] at h
      obtain ⟨⟨A,B⟩,hm,he⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simpa [weight] using ih hm
    | true =>
      simp only [splits,List.mem_append,List.mem_map] at h
      rcases h with h | h <;> obtain ⟨⟨A,B⟩,hm,he⟩ := h <;>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he <;> have hM := ih hm <;> simp [weight] <;> omega

theorem coefficient_add {R : Type*} [CommRing R] {n : ℕ}
    (S : Mask n) (a b : Jet R n) :
    S.coefficient (a+b) = S.coefficient a + S.coefficient b := by
  induction S with
  | empty => rfl
  | @snoc n S q ih =>
    let x : TrivSqZeroExt (Jet R n) (Jet R n) := a
    let y : TrivSqZeroExt (Jet R n) (Jet R n) := b
    change S.coefficient (if q then (x+y).snd else (x+y).fst) =
      S.coefficient (if q then x.snd else x.fst) +
        S.coefficient (if q then y.snd else y.fst)
    cases q <;> simp [ih]

/-- Recursive complementary convolution, with no reduction of a type
family beyond its newest square-zero extension. -/
def splitProduct {R : Type*} [CommRing R] :
    {n : ℕ} → Mask n → Jet R n → Jet R n → R
  | 0, .empty, x, y => x*y
  | _+1, .snoc S false, x, y =>
    S.splitProduct (TrivSqZeroExt.fst x) (TrivSqZeroExt.fst y)
  | _+1, .snoc S true, x, y =>
    S.splitProduct (TrivSqZeroExt.fst x) (TrivSqZeroExt.snd y) +
      S.splitProduct (TrivSqZeroExt.snd x) (TrivSqZeroExt.fst y)

set_option maxHeartbeats 20000 in
theorem coefficient_mul {R : Type*} [CommRing R] {n : ℕ}
    (S : Mask n) (a b : Jet R n) :
    S.coefficient (a*b) = S.splitProduct a b := by
  induction S with
  | empty => rfl
  | @snoc n S q ih =>
    let x : TrivSqZeroExt (Jet R n) (Jet R n) := a
    let y : TrivSqZeroExt (Jet R n) (Jet R n) := b
    cases q with
    | false =>
      change S.coefficient ((x*y).fst) = S.splitProduct x.fst y.fst
      exact ih x.fst y.fst
    | true =>
      change S.coefficient ((x*y).snd) =
        S.splitProduct x.fst y.snd + S.splitProduct x.snd y.fst
      rw [(marked_product_components n x y).2, coefficient_add]
      exact congrArg₂ (·+·) (ih x.fst y.snd) (ih x.snd y.fst)


/-- Spatial momentum follows the selected labels, including signed
frequencies and repeated labels at the same frequency. -/
def momentum : {n : ℕ} → Mask n → (Fin n → ℤ) → ℤ
  | _, .empty, _ => 0
  | n+1, .snoc S b, k => S.momentum (fun i => k i.castSucc) +
    (if b then k (Fin.last n) else 0)

theorem momentum_empty (k : Fin 0 → ℤ) : Mask.empty.momentum k = 0 := rfl

theorem momentum_snoc (S : Mask n) (b : Bool) (k : Fin (n+1) → ℤ) :
    (S.snoc b).momentum k = S.momentum (fun i => k i.castSucc) +
      (if b then k (Fin.last n) else 0) := rfl

theorem momentum_split {n : ℕ} (S : Mask n) {T V : Mask n}
    (h : (T,V) ∈ S.splits) (k : Fin n → ℤ) :
    T.momentum k + V.momentum k = S.momentum k := by
  induction S with
  | empty =>
    simp only [splits,List.mem_singleton] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  | @snoc n S b ih =>
    cases b with
    | false =>
      simp only [splits,List.mem_map] at h
      obtain ⟨⟨A,B⟩,hm,he⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simpa [momentum] using ih hm (fun i => k i.castSucc)
    | true =>
      simp only [splits,List.mem_append,List.mem_map] at h
      rcases h with h | h
      · obtain ⟨⟨A,B⟩,hm,he⟩ := h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        have he' := ih hm (fun i => k i.castSucc)
        simp [momentum]
        omega
      · obtain ⟨⟨A,B⟩,hm,he⟩ := h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        have he' := ih hm (fun i => k i.castSucc)
        simp [momentum]
        omega

theorem coefficient_zero {R : Type*} [CommRing R] {n : ℕ}
    (S : Mask n) : S.coefficient (0 : Jet R n) = 0 := by
  induction S with
  | empty => rfl
  | @snoc n S q ih =>
    change S.coefficient (if q then (0 : TrivSqZeroExt (Jet R n) (Jet R n)).snd
      else (0 : TrivSqZeroExt (Jet R n) (Jet R n)).fst) = 0
    cases q <;> exact ih

theorem coefficient_neg {R : Type*} [CommRing R] {n : ℕ}
    (S : Mask n) (x : Jet R n) : S.coefficient (-x) = -S.coefficient x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← coefficient_add, neg_add_cancel, coefficient_zero]

def inputProduct : {n : ℕ} → Mask n → (Fin n → ℤ) → ℤ
  | _, .empty, _ => 1
  | n+1, .snoc S b, k => S.inputProduct (fun i => k i.castSucc) *
    (if b then |k (Fin.last n)| else 1)

theorem inputProduct_pos {n : ℕ} (S : Mask n) (k : Fin n → ℤ) (hk : ∀ i, k i ≠ 0) :
    0 < S.inputProduct k := by
  induction S with
  | empty => change (0 : ℤ) < 1; decide
  | snoc S b ih =>
    have hb := ih (fun i => k i.castSucc) (fun i => hk i.castSucc)
    cases b with
    | false => simpa [inputProduct] using hb
    | true => simpa [inputProduct] using mul_pos hb (abs_pos.mpr (hk (Fin.last _)))

theorem momentum_le_inputProduct {n : ℕ} (S : Mask n) (k : Fin n → ℤ)
    (hk : ∀ i, k i ≠ 0) : |S.momentum k| ≤ (S.weight : ℤ)*S.inputProduct k := by
  induction S with
  | empty => rw [momentum_empty]; rfl
  | @snoc n S b ih =>
    let ks := fun i : Fin n => k i.castSucc
    have h := ih ks (fun i => hk i.castSucc)
    cases b with
    | false =>
      rw [momentum_snoc]
      change |S.momentum ks+0| ≤ ((S.weight+0:ℕ):ℤ)*(S.inputProduct ks*1)
      simpa only [add_zero,mul_one] using h
    | true =>
      let x := |k (Fin.last _)|
      let P := S.inputProduct ks
      have hP : 1 ≤ P := inputProduct_pos S ks (fun i => hk i.castSucc)
      have hx : 1 ≤ x := abs_pos.mpr (hk (Fin.last _))
      have hs : 0 ≤ (S.weight : ℤ) := Int.natCast_nonneg _
      have hle : (S.weight : ℤ)*P ≤ (S.weight : ℤ)*P*x :=
        le_mul_of_one_le_right (mul_nonneg hs (by omega)) hx
      have hle' : x ≤ P*x := le_mul_of_one_le_left (by omega) hP
      rw [momentum_snoc]
      change |S.momentum ks+k (Fin.last _)| ≤ ((S.weight+1:ℕ):ℤ)*(P*x)
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← mul_assoc]
      exact (abs_add_le _ _).trans (add_le_add (h.trans hle) hle')




end Mask
end KAM.I.Coeff

