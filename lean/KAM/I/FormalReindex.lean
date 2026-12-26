import KAM.I.FormalLabels
import KAM.I.FormalUniversal

namespace KAM.I.Coeff.Laurent

variable {S : Type*} [CommRing S]

theorem evaluateLabels_embed (φ : ℂ →+* S) (n : ℕ)
    (t : Fin n → S) (ht : ∀ i, t i*t i=0) (x : ℂ) :
    evaluateLabels φ n t ht (embedScalar n x) = φ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change evaluateLast
      (evaluateLabels φ n (fun i => t i.castSucc) (fun i => ht i.castSucc))
      (t (Fin.last n)) (ht (Fin.last n))
      (TrivSqZeroExt.inl (embedScalar n x)) = φ x
    rw [evaluateLast_inl]
    exact ih _ _

theorem evaluateLabels_label (φ : ℂ →+* S) (n : ℕ)
    (t : Fin n → S) (ht : ∀ i, t i*t i=0) (j : Fin n) :
    evaluateLabels φ n t ht (label n j) = t j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [label_last]
      exact evaluateLast_label _ _ _
    · rw [label_castSucc]
      change evaluateLast
        (evaluateLabels φ n (fun i => t i.castSucc) (fun i => ht i.castSucc))
        (t (Fin.last n)) (ht (Fin.last n))
        (TrivSqZeroExt.inl (label n i)) = t i.castSucc
      rw [evaluateLast_inl]
      exact ih _ _ i

/-- Reindexing independent labels does not alter their scalar coefficients. -/
def reindex (π : Fin n → Fin m) : Jet ℂ n →+* Jet ℂ m :=
  evaluateLabels (embedScalar m) n (fun i => label m (π i))
    (fun i => label_sq m (π i))

@[simp] theorem reindex_embed (π : Fin n → Fin m) (x : ℂ) :
    reindex π (embedScalar n x) = embedScalar m x :=
  evaluateLabels_embed _ _ _ _ _

@[simp] theorem reindex_label (π : Fin n → Fin m) (i : Fin n) :
    reindex π (label n i) = label m (π i) :=
  evaluateLabels_label _ _ _ _ _

end KAM.I.Coeff.Laurent

