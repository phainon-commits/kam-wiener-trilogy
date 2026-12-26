import KAM.I.FormalMomentum
import KAM.I.FormalDegree
import KAM.I.FormalLabels
import Mathlib.Algebra.Ring.GeomSum

open scoped BigOperators
namespace KAM.I.Coeff

theorem Mask.momentum_none (n : ℕ) (k : Fin n → ℤ) : (Mask.none n).momentum k=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Mask.none, Mask.momentum, ih]

theorem Mask.coefficient_embed {R : Type*} [CommRing R] {n : ℕ} (S : Mask n) (a : R) :
    S.coefficient (Laurent.embedScalar n a) = if S.weight=0 then a else 0 := by
  induction S with
  | empty => rfl
  | @snoc n S q ih =>
    let v := Laurent.embedScalar n a
    cases q with
    | false =>
      change S.coefficient (TrivSqZeroExt.inl v).fst =
        (if S.weight+0=0 then a else 0)
      simpa only [TrivSqZeroExt.fst_inl, add_zero] using ih
    | true =>
      change S.coefficient (TrivSqZeroExt.inl v).snd =
        (if S.weight+1=0 then a else 0)
      rw [TrivSqZeroExt.snd_inl, Mask.coefficient_zero, if_neg (by omega)]

theorem Mask.coefficient_label_zero {n : ℕ} (S : Mask n) (i : Fin n) (k : Fin n → ℤ)
    (hk : k i ≠ S.momentum k) : S.coefficient (Laurent.label n i)=0 := by
  induction S with
  | empty => exact Fin.elim0 i
  | @snoc n S q ih =>
    cases q with
    | false =>
      refine Fin.lastCases (motive := fun i => k i ≠ (S.snoc false).momentum k →
          (S.snoc false).coefficient (Laurent.label (n+1) i)=0) ?_ (fun j => ?_) i hk
      · intro _
        rw [Laurent.label_last]
        exact S.coefficient_zero
      · intro h
        rw [Laurent.label_castSucc]
        apply ih j (fun i => k i.castSucc)
        simpa [Mask.momentum] using h
    | true =>
      refine Fin.lastCases (motive := fun i => k i ≠ (S.snoc true).momentum k →
          (S.snoc true).coefficient (Laurent.label (n+1) i)=0) ?_ (fun j => ?_) i hk
      · intro h
        rw [Laurent.label_last]
        change S.coefficient (1 : Jet ℂ n) = 0
        have hw : S.weight ≠ 0 := by
          intro hS
          have hS0 := Mask.weight_eq_zero S hS
          subst S
          apply h
          simp [Mask.momentum, Mask.momentum_none]
        rw [← map_one (Laurent.embedScalar n), S.coefficient_embed, if_neg hw]
      · intro _
        rw [Laurent.label_castSucc]
        exact S.coefficient_zero

namespace Laurent

theorem HasMomentum.neg {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) : HasMomentum k (-f) := by
  intro S j hj
  rw [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,S.coefficient_neg,hf S j hj,neg_zero]

theorem HasMomentum.sub {k : Fin n → ℤ} {f g : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (hg : HasMomentum k g) : HasMomentum k (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem hasMomentum_scalar (k : Fin n → ℤ) (a : ℂ) :
    HasMomentum k (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (embedScalar n a)) := by
  intro S j hj
  rw [scalar_single]
  by_cases hi : j=0
  · subst j
    have hS : S.weight ≠ 0 := by
      intro h
      rw [Mask.weight_eq_zero S h, Mask.momentum_none] at hj
      exact hj rfl
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same,S.coefficient_embed,if_neg hS]
  · rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne hi,S.coefficient_zero]

theorem hasMomentum_one (k : Fin n → ℤ) : HasMomentum k 1 := by
  simpa only [map_one] using hasMomentum_scalar k 1

theorem HasMomentum.pow {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (m : ℕ) : HasMomentum k (f^m) := by
  induction m with
  | zero => simpa using hasMomentum_one k
  | succ m ih => rw [pow_succ]; exact ih.mul hf

theorem hasMomentum_sum {ι : Type*} (k : Fin n → ℤ) (I : Finset ι)
    (f : ι → Modes (Jet ℂ n)) (hf : ∀ i ∈ I, HasMomentum k (f i)) :
    HasMomentum k (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasMomentum_zero k
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem hasMomentum_wave (k : Fin n → ℤ) (i : Fin n) : HasMomentum k (wave n k i) := by
  intro S j hj
  by_cases h : j=k i
  · subst j
    rw [wave, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    exact S.coefficient_label_zero i k hj
  · rw [wave, AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne h,S.coefficient_zero]

/-- Taking the reciprocal of a series with body one does not change the
momentum assignment. -/
theorem HasMomentum.inv_of_body_one {k : Fin n → ℤ} {f g : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (hb : body n f=1) (hi : f*g=1) : HasMomentum k g := by
  obtain ⟨N,hN⟩ := nilpotent_body_zero n (1-f) (by simp [hb])
  let G : Modes (Jet ℂ n) := ∑ i ∈ Finset.range N, (1-f)^i
  have he : G*f=1 := by
    simpa only [G, sub_sub_cancel, hN, sub_zero] using geom_sum_mul_neg (1-f) N
  have hg : g=G := by
    calc
      _ = (G*f)*g := by rw [he,one_mul]
      _ = _ := by rw [mul_assoc,hi,mul_one]
  rw [hg]
  exact hasMomentum_sum _ _ _ (fun i _ => ((hasMomentum_one k).sub hf).pow i)


theorem HasMomentum.derivative {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (a : ℂ) : HasMomentum k (Laurent.derivative (embedScalar n a) f) := by
  unfold Laurent.derivative
  simpa only [map_mul,map_intCast] using hf.embed_multiplier (fun j : ℤ => a*(j : ℂ))

theorem HasMomentum.mean_mode {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) :
    HasMomentum k (algebraMap (Jet ℂ n) (Modes (Jet ℂ n)) (mean f)) := by
  intro S j hj
  rw [scalar_single, AddMonoidAlgebra.coeff_single]
  by_cases hj0 : j=0
  · subst j
    rw [Finsupp.single_eq_same, mean_apply]
    exact hf S 0 hj
  · rw [Finsupp.single_eq_of_ne hj0,S.coefficient_zero]



/-- On a fixed label component the multiplier is evaluated only at the
physical momentum. Thus one bound on that symbol controls the full row. -/
theorem HasMomentum.multiplier_row_norm {k : Fin n → ℤ} {f : Modes (Jet ℂ n)}
    (hf : HasMomentum k f) (s : ℤ → ℂ) (S : Mask n) (j : ℤ) (B : ℝ)
    (hs : ‖s (S.momentum k)‖ ≤ B) :
    ‖S.coefficient ((multiplier (fun i => embedScalar n (s i)) f).coeff j)‖ ≤
      B*‖S.coefficient (f.coeff j)‖ := by
  rw [multiplier_coeff, S.coefficient_scalar_mul, norm_mul]
  by_cases hj : j=S.momentum k
  · rw [hj]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  · rw [hf S j hj, norm_zero, mul_zero, mul_zero]

end Laurent
end KAM.I.Coeff

