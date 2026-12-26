import KAM.I.JetFinite
import KAM.I.JetResidual

/-! The response coefficients are triangular in the input order.
All updates are finite, including those at a Liouville rotation. -/
noncomputable section
namespace KAM.I.Jet
open Strip

theorem expCoeff_congr {a b : Coeffs} {n m j : ℕ} (hj : j < n) (hk : j < m)
    (he : ∀ i, i ≤ j → a i = b i) (d : ℕ) :
    expCoeff a d n j = expCoeff b d m j := by
  induction n generalizing m j d with
  | zero => omega
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        cases j with
        | zero => rfl
        | succ j =>
          change mulCoeff (shift a) (expCoeff a (d+1) n) j =
            mulCoeff (shift b) (expCoeff b (d+1) m) j
          unfold mulCoeff
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [shift,shift,he (i+1) (by omega),
            ih (j := j-i) (m := m) (by omega) (by omega)
              (fun r hr => he r (by omega)) (d+1)]

theorem composition_congr (s : Finset ℤ) (f : Seq) {a b : Coeffs} {n m j : ℕ}
    (hj : j < n) (hk : j < m) (he : ∀ i, i ≤ j → a i = b i) :
    composition s f a n j = composition s f b m j := by
  simp only [composition,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  unfold waveCoeff
  rw [expCoeff_congr (a := mode k • a) (b := mode k • b) hj hk (fun i hi => by
    simp only [Pi.smul_apply,he i hi])]

def update (ω : ℝ) (s : Finset ℤ) (f : Seq) (n : ℕ) (a : Coeffs) : Coeffs
  | 0 => 0
  | j+1 => Coeff.invertOffZero (divisor ω) (composition s f a n j)

def iterate (ω : ℝ) (s : Finset ℤ) (f : Seq) (n : ℕ) : ℕ → Coeffs
  | 0 => 0
  | m+1 => update ω s f n (iterate ω s f n m)

def formal (ω : ℝ) (s : Finset ℤ) (f : Seq) (n : ℕ) := iterate ω s f n n

variable {ω : ℝ} {s : Finset ℤ} {f : Seq} {n : ℕ}

theorem stable (ω : ℝ) (s : Finset ℤ) (f : Seq) (n m j : ℕ) (hj : j ≤ m) (hn : j ≤ n) :
    iterate ω s f n (m+1) j = iterate ω s f n m j := by
  induction m generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ m ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change Coeff.invertOffZero (divisor ω) (composition s f (iterate ω s f n (m+1)) n j) =
        Coeff.invertOffZero (divisor ω) (composition s f (iterate ω s f n m) n j)
      rw [composition_congr s f (a := iterate ω s f n (m+1)) (b := iterate ω s f n m)
        (n := n) (m := n) (j := j) (by omega) (by omega)
        (fun i hi => ih i (by omega) (by omega))]

theorem formal_recurrence (hω : ∀ i, i ≠ 0 → divisor ω i ≠ 0) (s : Finset ℤ)
    (f : Seq) (n : ℕ) : Recurrence ω s f n (formal ω s f n) := by
  constructor
  · unfold formal
    rw [← stable ω s f n n 0 (by omega) (by omega)]
    rfl
  intro j hj i hi
  unfold formal
  rw [← stable ω s f n n (j+1) (by omega) (by omega)]
  change Coeff.diagonal (divisor ω)
    (Coeff.invertOffZero (divisor ω) (composition s f (iterate ω s f n n) n j)) i = _
  rw [Coeff.diagonal_invertOffZero _ hω,Coeff.removeMean,if_neg hi]

theorem iterate_zero (ω : ℝ) (s : Finset ℤ) (f : Seq) (n m j : ℕ) :
    iterate ω s f n m j 0 = 0 := by
  cases m with
  | zero => rfl
  | succ m => cases j <;> simp [iterate,update,Coeff.invertOffZero]

theorem iterate_finite (ω : ℝ) (s : Finset ℤ) (f : Seq) (n m j : ℕ) :
    FiniteModes (iterate ω s f n m j) := by
  induction m generalizing j with
  | zero => exact .zero
  | succ m ih =>
    cases j with
    | zero => exact .zero
    | succ j => exact (FiniteModes.comp ih s f n j).inverse _

end KAM.I.Jet
