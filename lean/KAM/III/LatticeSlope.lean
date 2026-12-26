import KAM.III.LatticeOff
import KAM.III.MomentLoss

/-! The mean-free lattice projection has a gap of one full lattice unit. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
variable {q p a b c ρ σ : ℝ} {d : ℕ} {f g : Strip.Seq}

def positiveModes (U : ℕ) := {i : ℤ | (U:ℤ) ∣ i ∧ i ≠ 0}
def oscillation (U : ℕ) (f : Strip.Seq) := (positiveModes U).indicator f

theorem multiple_size (hi : i ∈ positiveModes U) : (U:ℝ) ≤ |(i:ℝ)| := by
  obtain ⟨hd,hn⟩ := hi
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≠ 0 := by intro hz; simp [hz] at hn
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg U)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by
    have h : (1:ℤ) ≤ |k| := Int.add_one_le_of_lt (abs_pos.mpr hk)
    exact_mod_cast h)

theorem oscillation_diff (U : ℕ) (f g : Strip.Seq) :
    oscillation U f - oscillation U g = oscillation U (f-g) := by
  funext i
  by_cases hi : i ∈ positiveModes U <;> simp [oscillation,hi]

theorem ordinary_jet (U : ℕ) (f : Strip.Seq) {m : ℕ} (hm : 0 < m) :
    Slow.jet m (oscillation U f) = Slow.jet m (keep U f) := by
  induction m with
  | zero => omega
  | succ m ih =>
    change D (Slow.jet m (oscillation U f)) = D (Slow.jet m (keep U f))
    by_cases h : 0 < m
    · rw [ih h]
    have he : m = 0 := by omega
    subst m
    change D (oscillation U f) = D (keep U f)
    funext i
    by_cases hi : i = 0
    · simp [hi,D,Coeff.diagonal_apply,mode]
    simp [D,Coeff.diagonal_apply,oscillation,positiveModes,keep,multiples,Set.indicator,hi]

theorem high_price (hu : 0 < U) {y θ : ℝ} (hn : 0 < y) (hc : 0 < c)
    (ht : (d:ℝ) ≤ θ) (hh : ρ+c/y ≤ σ) (hf : Mem σ f) (hb : size σ f ≤ a) :
    Control d U ρ (oscillation U f) (loss d θ c * (y/U)^θ * a) := by
  have hp := loss_pos d ((Nat.cast_nonneg d).trans ht) hc
  have h₀ : (0:ℝ) < U := Nat.cast_pos.mpr hu
  refine (strip hf hb).compare (scaled_pos h₀) (by positivity) ?_
  intro i
  by_cases hi : i ∈ positiveModes U
  · rw [oscillation,Set.indicator_of_mem hi,scaled,← mul_assoc (loss d θ c * _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left
      (scaled_spare_hi h₀ hn hc ht i (multiple_size hi)) (weight_pos ..).le).trans ?_
    rw [mul_left_comm,← weight_split]
    exact mul_le_mul_of_nonneg_left (weight_mono hh i) (by positivity)
  rw [oscillation,Set.indicator_of_notMem hi,norm_zero,mul_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (weight_pos ..).le (norm_nonneg _))

end KAM.III.Lattice
