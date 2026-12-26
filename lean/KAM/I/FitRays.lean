import KAM.I.FitCompact
import KAM.I.FitTail

/-! Quantitative shell estimates for compact sets of directions. -/
open Filter Topology
namespace KAM.I.Fit
open Grid
open Wiener (X)
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {L t c C a : ℝ} {d : ℕ} {y z : Y} {f : ℕ → Y}

theorem ray_low (ht : 0 < t) (hc : 0 < c) (hL : 0 < L)
    (hl : t*L ≤ c)
    (hf : ∀ i, ‖f i‖ ≤ C*a/L^d)
    (hs : Tendsto (fun n => t • row n f (t*L/(2*c))) atTop (𝓝 y))
    (hz : z = t • row (d+1) f (t*L/(2*c))) :
    ‖y-z‖ ≤ (2*C/(2*c)^(d+1)) * (t*L) * t^(d+1) * a := by
  have hu : |t*L/(2*c)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith
  rw [hz]
  apply (row_remainder hu hf hs (d+1)).trans
  rw [abs_of_pos ht,abs_of_nonneg (by positivity : 0 ≤ t*L/(2*c)),div_pow,mul_pow]
  apply le_of_eq
  rw [pow_succ L]
  field_simp

theorem ray_high (ht : 0 < t) (hc : 0 < c) (hL : 0 < L)
    (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hh : c < t*L)
    (hf : ∀ i, ‖f i‖ ≤ C*a/L^d)
    (hy : ‖y‖ ≤ t*(C*a/L^d))
    (hz : z = t • row (d+1) f (t*L/(2*c))) :
    ‖y-z‖ ≤ ((d+2:ℝ)*C/c^d) * t^(d+1) * a := by
  let b := (t*L/c)^d*(C*a/L^d)
  have hu : 1 ≤ t*L/c := (le_div_iff₀ hc).mpr (by simpa using hh.le)
  have hb : C*a/L^d ≤ b := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu)
  have he : ‖row (d+1) f (t*L/(2*c))‖ ≤ (d+1:ℝ)*b := by
    unfold row
    apply (norm_sum_le _ _).trans
    have h (i : ℕ) (hi : i ∈ Finset.range (d+1)) :
        ‖(t*L/(2*c))^i • f i‖ ≤ b := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have hv : t*L/(2*c) ≤ t*L/c :=
        div_le_div_of_nonneg_left (by positivity) hc (by linarith)
      exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hv i).trans
        (pow_le_pow_right₀ hu (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
        (hf i) (norm_nonneg _) (by positivity)
    simpa using Finset.sum_le_sum h
  apply (norm_sub_le _ _).trans
  rw [hz,norm_smul,Real.norm_of_nonneg ht.le]
  apply (add_le_add (hy.trans (mul_le_mul_of_nonneg_left hb ht.le))
    (mul_le_mul_of_nonneg_left he ht.le)).trans
  apply le_of_eq
  unfold b
  rw [div_pow,mul_pow,pow_succ t]
  field_simp
  ring

/-- Pointwise along the prefixes, for each radius in the allowed interval.
The order of expansion is d+1. -/
structure RayShell (d : ℕ) (t c C : ℝ) (F T : X → Y) : Prop where
  zero : F 0 = T 0
  limit : ∀ x, ‖x‖ ≤ 1 →
    Tendsto (fun n => F (t • pref (n+1) x)) atTop (𝓝 (F (t • x)))
  series : ∀ x, ‖x‖ ≤ 1 → ∀ i,
    ∃ f : ℕ → Y, (∀ j, ‖f j‖ ≤ C*mass x i/(size i : ℝ)^d) ∧
      inc (fun n => T (t • pref n x)) i = t • row (d+1) f (t*size i/(2*c)) ∧
      (t*size i ≤ c → Tendsto (fun n => t • row n f (t*size i/(2*c))) atTop
        (𝓝 (inc (fun n => F (t • pref n x)) i))) ∧
      (c < t*size i → ‖inc (fun n => F (t • pref n x)) i‖ ≤
        t*(C*mass x i/(size i : ℝ)^d))

end KAM.I.Fit
