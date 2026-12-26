import KAM.I.FormalFourierDegree
import KAM.I.FormalForce

namespace KAM.I.Coeff

def Mask.select : {n : ℕ} → (S : Mask n) → Fin S.weight → Fin n
  | _, .empty, i => Fin.elim0 i
  | _, .snoc S false, i => (S.select i).castSucc
  | _, .snoc S true, i => Fin.lastCases (Fin.last _) (fun h => (S.select h).castSucc) i

namespace Laurent

def stripLabel (R : Type*) [CommRing R] (n : ℕ) : Jet R (n+1) →+* Jet R n :=
  (TrivSqZeroExt.fstHom (Jet R n) (Jet R n) (Jet R n)).toRingHom

def mapBoth {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    TrivSqZeroExt R R →+* TrivSqZeroExt S S where
  toFun x := ⟨φ x.fst,φ x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add φ x.fst y.fst
    · exact map_add φ x.snd y.snd
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul φ x.fst y.fst
    · change φ (x.fst*y.snd+x.snd*y.fst)=φ x.fst*φ y.snd+φ x.snd*φ y.fst
      simp only [map_add,map_mul]

@[simp] theorem mapBoth_fst {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : TrivSqZeroExt R R) : (mapBoth φ x).fst=φ x.fst := rfl

@[simp] theorem mapBoth_snd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : TrivSqZeroExt R R) : (mapBoth φ x).snd=φ x.snd := rfl

/-- Quotient by the labels absent from a mask, keeping retained labels in
their original order. -/
def restrictLabels {R : Type*} [CommRing R] :
    {n : ℕ} → (S : Mask n) → Jet R n →+* Jet R S.weight
  | _, .empty => RingHom.id _
  | n+1, .snoc S false => (restrictLabels S).comp (stripLabel R n)
  | _, .snoc S true => mapBoth (restrictLabels S)

theorem restrictLabels_embed {R : Type*} [CommRing R] {n : ℕ}
    (S : Mask n) (a : R) :
    restrictLabels S (embedScalar n a)=embedScalar S.weight a := by
  induction S with
  | empty => rfl
  | snoc S b ih =>
    cases b
    · exact ih
    · apply TrivSqZeroExt.ext
      · exact ih
      · change restrictLabels S 0=0
        exact map_zero _

theorem restrictLabels_top {R : Type*} [CommRing R] {n : ℕ} (S : Mask n)
    (x : Jet R n) : (Mask.all S.weight).coefficient (restrictLabels S x)=S.coefficient x := by
  induction S with
  | empty => rfl
  | snoc S b ih =>
    cases b
    · exact ih (TrivSqZeroExt.fst x)
    · exact ih (TrivSqZeroExt.snd x)

@[simp] theorem restrictLabels_castSucc_false {n : ℕ} (S : Mask n) (x : Jet ℂ n) :
    restrictLabels (S.snoc false) (liftLabel n x)=restrictLabels S x := rfl

@[simp] theorem restrictLabels_castSucc_true {n : ℕ} (S : Mask n) (x : Jet ℂ n) :
    restrictLabels (S.snoc true) (liftLabel n x)=liftLabel S.weight (restrictLabels S x) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change restrictLabels S 0=0
    exact map_zero _

@[simp] theorem restrictLabels_last_false {n : ℕ} (S : Mask n) :
    restrictLabels (S.snoc false) (label (n+1) (Fin.last n))=0 := by
  rw [label_last]
  change restrictLabels S 0=0
  exact map_zero _

@[simp] theorem restrictLabels_last_true {n : ℕ} (S : Mask n) :
    restrictLabels (S.snoc true) (label (n+1) (Fin.last n))=label (S.weight+1) (Fin.last _) := by
  rw [label_last,label_last]
  apply TrivSqZeroExt.ext
  · change restrictLabels S 0=0
    exact map_zero _
  · change restrictLabels S 1=1
    exact map_one _

end Laurent
end KAM.I.Coeff
