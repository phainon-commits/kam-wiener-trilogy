import KAM.III.MomentAlgebra
import KAM.III.SlowIncrement

/-! Polynomial weights for physical derivatives on the fast scale. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}


def step (U : ℝ) (i : ℤ) := 1+|(i:ℝ)|/U
def scaled (d : ℕ) (U ρ : ℝ) (i : ℤ) := weight ρ i * (step U i)^d
abbrev Control (d : ℕ) (U ρ : ℝ) (f : Strip.Seq) (a : ℝ) := Bound (scaled d U ρ) f a

theorem step_one (hu : 0 < U) (i : ℤ) : 1 ≤ step U i :=
  le_add_of_nonneg_right (by positivity)

theorem step_pos (hu : 0 < U) (i : ℤ) : 0 < step U i := zero_lt_one.trans_le (step_one hu i)

theorem step_mul (hu : 0 < U) (i j : ℤ) : step U (i+j) ≤ step U i * step U j := by
  unfold step
  rw [Int.cast_add]
  have he := div_le_div_of_nonneg_right (abs_add_le (i:ℝ) (j:ℝ)) hu.le
  rw [add_div] at he
  linarith only [he,show 0 ≤ |(i:ℝ)|/U*(|(j:ℝ)|/U) by positivity]

theorem scaled_pos (hu : 0 < U) (i : ℤ) : 0 < scaled d U ρ i :=
  mul_pos (weight_pos ..) (pow_pos (step_pos hu i) _)

theorem scaled_good (hu : 0 < U) (hρ : 0 ≤ ρ) : Regular (scaled d U ρ) := by
  refine ⟨scaled_pos hu,by simp [scaled,step],?_⟩
  intro i j
  unfold scaled
  refine (mul_le_mul (weight_add hρ i j) (pow_le_pow_left₀ (step_pos hu (i+j)).le
    (step_mul hu i j) d) (pow_nonneg (step_pos hu _).le _)
      (mul_nonneg (weight_pos ..).le (weight_pos ..).le)).trans_eq ?_
  rw [mul_pow]
  ring

theorem Bound.lower {e : ℕ} (h : Control d U ρ f a) (hu : 0 < U) (he : e ≤ d)
    (hs : σ ≤ ρ) : Control e U σ f a :=
  h.mono (scaled_pos hu) fun k => mul_le_mul (weight_mono hs k)
    (pow_le_pow_right₀ (step_one hu k) he) (pow_nonneg (step_pos hu k).le _) (weight_pos ..).le

theorem Bound.plain (h : Control d U ρ f a) (hu : 0 < U) :
    Mem ρ f ∧ size ρ f ≤ a :=
  unstrip (h.mono (weight_pos _) fun k =>
    le_mul_of_one_le_right (weight_pos ..).le (one_le_pow₀ (step_one hu k)))

theorem scaled_jet (hu : 0 < U) (i : ℤ) :
    ‖mode i‖ ≤ 2*Real.pi*U * step U i := by
  rw [norm_mode,step,mul_add,mul_one, mul_assoc (2*Real.pi) U, mul_div_cancel₀ _ hu.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem Bound.first (h : Control (d+1) U ρ f a) (hu : 0 < U) :
    Control d U ρ (D f) (2*Real.pi*U*a) := by
  refine h.compare (scaled_pos hu) (by positivity) ?_
  intro k
  rw [D,Coeff.diagonal_apply,norm_mul,scaled,scaled,pow_succ]
  have hp := step_pos hu k
  have hw := weight_pos ρ k
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (scaled_jet hu k)
    (norm_nonneg _)) (by positivity)).trans_eq (by ring)

theorem Bound.jet {m : ℕ} (h : Control (d+m) U ρ f a) (hu : 0 < U) :
    Control d U ρ (Slow.jet m f) ((2*Real.pi*U)^m*a) := by
  induction m generalizing d with
  | zero => rw [pow_zero,one_mul]; exact h
  | succ m ih =>
    rw [show d+(m+1)=d+1+m by omega] at h
    rw [pow_succ',mul_assoc]
    exact (ih h).first hu

end KAM.III.Moment
