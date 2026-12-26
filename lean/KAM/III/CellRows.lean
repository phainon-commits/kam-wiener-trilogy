import KAM.III.CellSampling
import KAM.III.CellPositiveLag
import KAM.III.CellRefold

/-! Joint row counting and differencing without discarding the signs within a cell block. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}


variable {S T : Finset ℤ} {A : ℤ → ℝ → ℂ}

def block (S : Finset ℤ) (A : ℤ → ℝ → ℂ) (x : ℝ) := ∑ n ∈ S, A n x
def corr (P : ℕ) (S : Finset ℤ) (A : ℤ → ℝ → ℂ) (ν : ℕ) :=
  signed (step P) S (fun i => pack P (A i)) ν

theorem block_moment (S : Finset ℤ) (ha : ∀ i, Field (A i)) (k : ℤ) :
    moment (block S A) k = ∑ i ∈ S, moment (A i) k := by
  unfold moment block
  simp_rw [sum_mul]
  exact intervalIntegral.integral_finsetSum
    (s:=S) (fun i _ => ((ha i).product (Field.char (-k))).integrate _ _)

theorem rows (hp : 0 < P) (hD : 0 < D) (ha : ∀ i, Field (A i))
    (hs : ∀ i ∉ S, ∀ x, A i x = 0)
    (hT : ∀ k ∈ range D, S.map (shiftEmbedding k) ⊆ T) (R : Finset ℤ) :
    (P:ℝ)*(∑ m ∈ R, ‖∑ n ∈ S, moment (A n) ((P:ℤ)*m)‖)^2 ≤
    (R.card:ℝ)*((2*T.card:ℝ)*((∑ j ∈ range D, ‖corr P S A j‖)/D)) := by
  have h₁ : Field (block S A) := Field.total (J:=S) (f:=A) (fun i _ => ha i)
  have h₂ := reachable hp h₁ R
  simp_rw [block_moment S ha] at h₂
  have ht (i : ℤ) (hi : i ∉ S) (x : ℝ) : pack P (A i) x = 0 := by
    simp [pack,hs i hi]
  have he (x : ℝ) : pack P (block S A) x = ∑ i ∈ S, pack P (A i) x := by
    unfold pack block
    rw [sum_comm]
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  unfold power
  simp_rw [he]
  exact first_average (step_pos hp).le hD (fun i => (ha i).fold P) ht hT

theorem lag_poisson (hp : 0 < P) (ha : ∀ i, Field (A i)) (hi : ∀ i, Inside (A i))
    (S : Finset ℤ) (ν : ℕ) :
    corr P S A ν =
      ∑ j ∈ indices P, ∑ n ∈ S,
        cross 1 (fun x => A (n+ν) (x+node P j)) (A n) := by
  have h (n : ℤ) := (((ha (n+ν)).fold P).product ((ha n).fold P).conjugate).integrate 0 (step P)
  unfold corr signed lag cellCorrelation
  rw [intervalIntegral.integral_finsetSum (s:=S) (fun n _ => h n),sum_comm (s:=indices P)]
  exact sum_congr rfl fun n _ => poisson hp (ha (n+ν)) (ha n) (hi (n+ν))

end KAM.III.Cells
