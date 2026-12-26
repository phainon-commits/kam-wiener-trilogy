import KAM.I.CoeffJet
import Mathlib.Tactic.Ring

namespace KAM.I.Coeff

/-- Adjoining one commuting scalar square-zero variable has a universal
evaluation homomorphism. -/
def evaluateLast {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (t : S) (ht : t*t=0) :
    TrivSqZeroExt R R →+* S where
  toFun x := φ x.fst+t*φ x.snd
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp [map_add]; ring
  map_mul' x y := by
    have hm : (x*y).snd = x.fst*y.snd+x.snd*y.fst := by
      simp [TrivSqZeroExt.snd_mul,mul_comm]
    rw [TrivSqZeroExt.fst_mul, hm, map_mul, map_add, map_mul, map_mul]
    have hz : t*φ x.snd*(t*φ y.snd)=0 := by
      calc
        _ = (t*t)*(φ x.snd*φ y.snd) := by ring
        _ = 0 := by rw [ht,zero_mul]
    simp only [add_mul, mul_add, hz, add_zero]
    ring

@[simp] theorem evaluateLast_inl {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (t : S) (ht : t*t=0) (x : R) :
    evaluateLast φ t ht (TrivSqZeroExt.inl x) = φ x := by simp [evaluateLast]

@[simp] theorem evaluateLast_label {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (t : S) (ht : t*t=0) :
    evaluateLast φ t ht (TrivSqZeroExt.inr 1) = t := by simp [evaluateLast]

/-- Evaluation under any tuple of commuting square-zero target elements. -/
def evaluateLabels {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (n : ℕ) → (t : Fin n → S) → (∀ i, t i*t i=0) → Jet R n →+* S
  | 0, _, _ => φ
  | n+1, t, ht =>
    evaluateLast (evaluateLabels φ n (fun i => t i.castSucc) (fun i => ht i.castSucc))
      (t (Fin.last n)) (ht (Fin.last n))

end KAM.I.Coeff

