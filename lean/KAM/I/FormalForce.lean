import KAM.I.FormalLabels
import KAM.I.FormalExtend

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

def scalarCharacter (z : ℂˣ) (n : ℕ) : Character (Jet ℂ n) :=
  (unitCharacter z).map (embedScalar n)

noncomputable def forcePotential (n : ℕ) (k : Fin n → ℤ) (a : ℂ)
    (N : ℕ) (u : Modes (Jet ℂ n)) : Modes (Jet ℂ n) :=
  potential (Fin n) (wave n k)
    (fun i => expCoefficients (embedScalar n) (a*(k i : ℂ)))
    (fun i => embedScalar n (a*(k i : ℂ))) N u

noncomputable def forceCompose (n : ℕ) (k : Fin n → ℤ) (a : ℂ)
    (N : ℕ) (u : Modes (Jet ℂ n)) : Modes (Jet ℂ n) :=
  compose (Fin n) (wave n k)
    (fun i => expCoefficients (embedScalar n) (a*(k i : ℂ))) N u

theorem forceCompose_stable (n : ℕ) (k : Fin n → ℤ) (a : ℂ)
    (N : ℕ) (u : Modes (Jet ℂ n)) (h : u^N=0) :
    forceCompose n k a (N+1) u = forceCompose n k a N u := by
  simp only [forceCompose, compose, jetExp_stable _ N u h]

theorem wave_eigen (n : ℕ) (k : Fin n → ℤ) (i : Fin n) (a : ℂ) :
    derivative (embedScalar n a) (wave n k i) =
      algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (embedScalar n (a*(k i : ℂ))) * wave n k i := by
  rw [wave, derivative, multiplier_single, scalar_single, AddMonoidAlgebra.single_mul_single,
    zero_add, map_mul, map_intCast]

theorem scalarMap_jetExp {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (c : ℕ → K) (N : ℕ) (u : Modes K) :
    scalarMap φ (jetExp c N u) = jetExp (φ ∘ c) N (scalarMap φ u) := by
  unfold jetExp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, map_pow, scalar_single, scalar_single, scalarMap_single]
  rfl

theorem liftLabel_forceCompose (n : ℕ) (k : Fin (n+1) → ℤ) (a : ℂ)
    (N : ℕ) (u : Modes (Jet ℂ n)) :
    scalarMap (liftLabel n) (forceCompose n (fun i => k i.castSucc) a N u) =
      ∑ i : Fin n, wave (n+1) k i.castSucc *
        jetExp (expCoefficients (embedScalar (n+1)) (a*(k i.castSucc : ℂ))) N
          (scalarMap (liftLabel n) u) := by
  unfold forceCompose compose
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, wave_castSucc, scalarMap_jetExp]
  rfl

theorem forceCompose_last (n : ℕ) (k : Fin (n+1) → ℤ) (a : ℂ)
    (N : ℕ) (u : Modes (Jet ℂ (n+1))) :
    forceCompose (n+1) k a N u =
      (∑ i : Fin n, wave (n+1) k i.castSucc *
         jetExp (expCoefficients (embedScalar (n+1)) (a*(k i.castSucc : ℂ))) N u)
       + label (n+1) (Fin.last n) •
         (AddMonoidAlgebra.single (k (Fin.last n)) (1 : Jet ℂ (n+1)) *
           jetExp (expCoefficients (embedScalar (n+1)) (a*(k (Fin.last n) : ℂ))) N u) := by
  unfold forceCompose compose
  rw [Fin.sum_univ_castSucc]
  congr 1
  rw [Algebra.smul_def, scalar_single, ← mul_assoc,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one, wave]

theorem liftLabel_delta (z : ℂˣ) (n : ℕ) (u : Modes (Jet ℂ n)) :
    scalarMap (liftLabel n) ((scalarCharacter z n).delta u) =
      (scalarCharacter z (n+1)).delta (scalarMap (liftLabel n) u) := by
  rw [scalarMap_delta]
  rfl

end KAM.I.Coeff.Laurent

