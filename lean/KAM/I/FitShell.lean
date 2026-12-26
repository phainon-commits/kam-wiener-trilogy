import KAM.I.WienerProject
import KAM.I.DiffSeries

/-! Dyadic shells of the real Wiener ball. Index zero is the zero prefix. -/
open Filter Topology
noncomputable section
namespace KAM.I.Fit
open Wiener

def size (n : ℕ) : ℕ := 2^n

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

theorem size_mono : Monotone size := fun _ _ h =>
  Nat.pow_le_pow_right (by decide) h

theorem size_limit : Tendsto size atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans (Nat.lt_two_pow_self (n := n)).le

def pref (n : ℕ) : X →L[ℝ] X :=
  Nat.rec (motive := fun _ => X →L[ℝ] X) 0 (fun i _ => proj (size i)) n

theorem nested {M N : ℕ} (h : M ≤ N) (x : X) :
    proj M (proj N x) = proj M x := by
  apply Subtype.ext
  apply lp.ext
  funext i
  simp only [proj_apply]
  split
  · rename_i hi
    rw [if_pos (hi.trans h)]
  · rfl

theorem pref_norm (n : ℕ) (x : X) : ‖pref n x‖ ≤ ‖x‖ := by
  cases n with
  | zero => simp [pref]
  | succ n => exact proj_norm _ _

theorem pref_limit (x : X) : Tendsto (fun n => pref (n+1) x) atTop (𝓝 x) :=
  (tendsto_proj x).comp size_limit

def mass (x : X) (n : ℕ) : ℝ := ‖pref (n+1) x - pref n x‖

theorem mass_nonneg (x : X) (n : ℕ) : 0 ≤ mass x n := norm_nonneg _

theorem mass_add (x : X) (n : ℕ) :
    ‖pref n x‖ + mass x n = ‖pref (n+1) x‖ := by
  cases n with
  | zero => simp [mass, pref]
  | succ n =>
    have h := proj_sum (size n) (proj (size (n+1)) x)
    rw [nested (size_mono (Nat.le_succ n))] at h
    exact h

theorem mass_total (x : X) (N : ℕ) :
    ∑ i ∈ Finset.range N, mass x i = ‖pref N x‖ := by
  induction N with
  | zero => simp [pref]
  | succ N ih => rw [Finset.sum_range_succ, ih, mass_add]

variable {Y : Type*} [NormedAddCommGroup Y]

def inc (g : ℕ → Y) (i : ℕ) := g (i+1) - g i

theorem sum_inc (g : ℕ → Y) (N : ℕ) :
    ∑ i ∈ Finset.range N, inc g i = g N - g 0 :=
  Finset.sum_range_sub g N

theorem telescope {F T : ℕ → Y} {y z : Y} {x : X} {B : ℝ}
    (hzero : F 0 = T 0)
    (hF : Tendsto (fun n => F (n+1)) atTop (𝓝 y))
    (hT : Tendsto (fun n => T (n+1)) atTop (𝓝 z))
    (hb : ∀ i, ‖inc F i - inc T i‖ ≤ B * mass x i) :
    ‖y-z‖ ≤ B * ‖x‖ := by
  have h : Tendsto (fun n => B * ‖pref (n+1) x‖) atTop (𝓝 (B*‖x‖)) :=
    tendsto_const_nhds.mul (pref_limit x).norm
  apply le_of_tendsto_of_tendsto' (hF.sub hT).norm h
  intro n
  change ‖F (n+1) - T (n+1)‖ ≤ B * ‖pref (n+1) x‖
  have he := (norm_sum_le (Finset.range (n+1)) (fun i => inc F i - inc T i)).trans
    (Finset.sum_le_sum (fun i _ => hb i))
  rw [Finset.sum_sub_distrib, sum_inc, sum_inc, hzero, sub_sub_sub_cancel_right,
    ← Finset.mul_sum, mass_total] at he
  exact he

end KAM.I.Fit

