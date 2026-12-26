import KAM.III.Params
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace KAM.III.History
open Filter Topology

def phi : ℝ := (1+Real.sqrt 5)/2
def golden : ℝ := 1/phi

theorem phi_bounds : 1 < phi ∧ phi < 2 := by
  have he : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 5
  unfold phi
  constructor <;> nlinarith

theorem golden_bounds : 0 < golden ∧ golden ≤ 1 :=
  ⟨one_div_pos.mpr (zero_lt_one.trans phi_bounds.1),
    (div_le_one₀ (zero_lt_one.trans phi_bounds.1)).2 phi_bounds.1.le⟩

def ratioStep (x : ℝ) := 1/(1+x)

theorem golden_fixed : ratioStep golden = golden := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h := golden_bounds.1
  unfold ratioStep golden
  have hp : 0 < phi := zero_lt_one.trans phi_bounds.1
  have he : phi^2 = phi+1 := by unfold phi; nlinarith
  have hg : 1+1/phi = phi := by
    calc
      _ = (phi+1)/phi := by field_simp [hp.ne']
      _ = _ := (div_eq_iff hp.ne').2 (by linarith only [he])
  rw [hg]

theorem ratioStep_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ratioStep x :=
  (one_div_pos.mpr (by positivity)).le

theorem ratioStep_twice {x : ℝ} (hx : 0 ≤ x) :
    ratioStep (ratioStep x) = (1+x)/(2+x) := by
  unfold ratioStep
  field_simp
  ring

theorem ratio_contraction {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |ratioStep (ratioStep x)-ratioStep (ratioStep y)| ≤ (1/4)*|x-y| := by
  rw [ratioStep_twice hx,ratioStep_twice hy]
  have hxp : 0 < 2+x := by positivity
  have hyp : 0 < 2+y := by positivity
  rw [show (1+x)/(2+x)-(1+y)/(2+y) = (x-y)/((2+x)*(2+y)) by
    field_simp [hxp.ne',hyp.ne']; ring,abs_div,abs_of_pos (mul_pos hxp hyp)]
  rw [div_le_iff₀ (mul_pos hxp hyp)]
  have hd : 4 ≤ (2+x)*(2+y) := by nlinarith [mul_nonneg hx hy]
  have hh := mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num : 0 ≤ (1/4:ℝ)) (abs_nonneg (x-y)))
  linarith only [hh]

theorem ratioStep_apart {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |ratioStep x-ratioStep y| ≤ |x-y| := by
  have hxp : 0 < 1+x := by positivity
  have hyp : 0 < 1+y := by positivity
  unfold ratioStep
  rw [show 1/(1+x)-1/(1+y) = (y-x)/((1+x)*(1+y)) by
    field_simp [hxp.ne',hyp.ne']; ring,abs_div,abs_sub_comm y x,abs_of_pos (mul_pos hxp hyp)]
  apply (div_le_iff₀ (mul_pos hxp hyp)).2
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  nlinarith [mul_nonneg hx hy]

theorem golden_iterate_even (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    |(ratioStep^[2*n]) x-golden| ≤ (1/4:ℝ)^n*|x-golden| := by
  have hnn (m : ℕ) : 0 ≤ (ratioStep^[m]) x := by
    induction m with
    | zero => exact hx
    | succ m ih => rw [Function.iterate_succ_apply']; exact ratioStep_nonneg ih
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (ratioStep^[2*(n+1)]) x =
        ratioStep (ratioStep ((ratioStep^[2*n]) x)) := by
      rw [show 2*(n+1)=2+2*n by omega,Function.iterate_add_apply]
      rfl
    rw [hstep]
    have he := ratio_contraction (hnn (2*n)) golden_bounds.1.le
    rw [golden_fixed,golden_fixed] at he
    exact (he.trans (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq
      (by rw [pow_succ]; ring)

end KAM.III.History


