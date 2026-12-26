import KAM.I.FormalMasks
import KAM.I.FormalJetLaurent

namespace KAM.I.Coeff.Mask

theorem coefficient_scalar_mul {R : Type*} [CommRing R] {n : ℕ}
    (S : Mask n) (a : R) (x : Jet R n) :
    S.coefficient (Laurent.embedScalar n a*x) = a*S.coefficient x := by
  induction S with
  | empty => rfl
  | @snoc n S q ih =>
    let y : TrivSqZeroExt (Jet R n) (Jet R n) := x
    let a' := Laurent.embedScalar n a
    cases q with
    | false =>
      change S.coefficient ((TrivSqZeroExt.inl a' * y).fst) = a*S.coefficient y.fst
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, ih]
    | true =>
      change S.coefficient ((TrivSqZeroExt.inl a' * y).snd) = a*S.coefficient y.snd
      rw [(marked_product_components n (TrivSqZeroExt.inl a') y).2,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero, ih]

end KAM.I.Coeff.Mask

