import KAM.I.ShellRowsJetCompose
import KAM.I.FormalFinitePicard
/-! Substitution of the common nilpotent scalar into time coefficients. -/
noncomputable section
namespace KAM.I.Shell.Temporal
open Coeff.Laurent
open Strip (spike conv mode)
open KAM.I.Jet

variable {n : ℕ} {a b : Coeffs}

def invSymbol (ω : ℝ) (j : ℤ) : ℂ :=
  if j = 0 then 0 else (KAM.I.Jet.divisor ω j)⁻¹

theorem symbols (ω : ℝ) {z : ℂˣ} (hz : ∀ j : ℤ, (↑(z^j) : ℂ) = Strip.wave j ω)
    (j : ℤ) :
    forwardSymbol z j * backwardSymbol z j = invSymbol ω j := by
  by_cases hj : j = 0
  · simp [hj,forwardSymbol,backwardSymbol,invSymbol]
  have hneg : Strip.wave (-j) ω = Strip.wave j (-ω) := by
    unfold Strip.wave mode
    congr 1
    simp
  have hm : Strip.wave j ω * Strip.wave j (-ω) = 1 := by
    rw [← Strip.wave_translate,add_neg_cancel]
    simp [Strip.wave]
  rw [forwardSymbol,backwardSymbol,invSymbol,if_neg hj,if_neg hj,if_neg hj,
    ← mul_inv,hz,hz,hneg,KAM.I.Jet.divisor]
  congr 1
  linear_combination -hm

theorem atom_inv (ω : ℝ) {f : Strip.Seq} (hf : FiniteModes f) :
    atom n (Coeff.invertOffZero (KAM.I.Jet.divisor ω) f) =
      multiplier (fun i => embedScalar n (invSymbol ω i)) (atom n f) := by
  apply AddMonoidAlgebra.coeff_injective
  ext i
  rw [atom,atom,scalarMap_coeff,multiplier_coeff,scalarMap_coeff,encode_coeff hf,
    encode_coeff (hf.inverse _),Coeff.invertOffZero,Coeff.diagonal_apply,map_mul]
  rfl

theorem sub_inverse (ω : ℝ) (d : ℕ) (ha : finite a) :
    sub (time n) d (fun i => Coeff.invertOffZero (KAM.I.Jet.divisor ω) (a i)) =
      multiplier (fun j => embedScalar n (invSymbol ω j)) (sub (time n) d a) := by
  induction d generalizing a with
  | zero => simp [sub]
  | succ d ih =>
    rw [sub_step,sub_step,atom_inv ω (ha 0),map_add]
    change _ + time n * sub (time n) d
      (fun i => Coeff.invertOffZero (KAM.I.Jet.divisor ω) (shift a i)) = _
    rw [ih ha.tail,time,← Algebra.smul_def,← Algebra.smul_def,map_smul]

def baseFrequency : ℂ := 2 * (Real.pi:ℂ) * Complex.I

theorem mode_eq (q : ℤ) : mode q = baseFrequency * (q : ℂ) := by
  simp only [mode,baseFrequency,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
  ring

theorem sub_update (ω : ℝ) {z : ℂˣ} (hz : ∀ j : ℤ, (↑(z^j) : ℂ) = Strip.wave j ω)
    (F : Finset ℤ) (f : Strip.Seq) (ha : finite a) (h₀ : a 0 = 0) :
    sub (time n) (n+1) (update ω F f n a) =
      finitePicard z baseFrequency F (fun q => clock n * embedScalar n (f q))
        (sub (time n) (n+1) a) := by
  have hc : finite (composition F f a n) := FiniteModes.comp ha F f n
  rw [sub_step]
  change atom n 0 + time n * sub (time n) n
    (fun j => Coeff.invertOffZero (KAM.I.Jet.divisor ω) (composition F f a n j)) = _
  rw [atom_zero,zero_add,sub_inverse ω n hc]
  have he (u : RingAt n) (m : ℤ → Coeff.Jet ℂ n) :
      time n * multiplier m u = multiplier m (time n * u) := by
    rw [time,← Algebra.smul_def,← Algebra.smul_def,map_smul]
  rw [he,sub_composition F f ha h₀,polynomial,finitePicard]
  simp only [mode_eq,symbols ω hz]

theorem sub_iterate (ω : ℝ) {z : ℂˣ} (hz : ∀ j : ℤ, (↑(z^j) : ℂ) = Strip.wave j ω)
    (F : Finset ℤ) (f : Strip.Seq) (n m : ℕ) :
    (finitePicard z baseFrequency F (fun q => clock n * embedScalar n (f q)))^[m] 0 =
      sub (time n) (n+1) (iterate ω F f n m) := by
  induction m with
  | zero => rw [Function.iterate_zero_apply,sub_series];simp [iterate]
  | succ m ih =>
    have h₀ : iterate ω F f n m 0 = 0 := by cases m <;> rfl
    have hm : finite (iterate ω F f n m) := iterate_finite _ _ _ _ _
    rw [Function.iterate_succ_apply',ih,iterate,sub_update ω hz F f hm h₀]

theorem diagonal_time (ω : ℝ) {z : ℂˣ} (hz : ∀ j : ℤ, (↑(z^j) : ℂ) = Strip.wave j ω)
    (F : Finset ℤ) (f : Strip.Seq) (n : ℕ) (j : ℤ) :
    (Coeff.Mask.all n).coefficient
      (((finitePicard z baseFrequency F
        (fun q => clock n * embedScalar n (f q)))^[n+1] 0).coeff j) =
      (n.factorial:ℂ) * formal ω F f n n j := by
  have hm : finite (iterate ω F f n (n+1)) := iterate_finite _ _ _ _ _
  rw [sub_iterate ω hz,top_sub n hm,stable ω F f n n n le_rfl le_rfl]
  rfl

end KAM.I.Shell.Temporal
