import KAM.I.FitTail

/-! Radius-dependent approximation. The finite polynomials are indexed by
prefix number. No bounded infinite Taylor operator is needed. -/
open Filter Topology
namespace KAM.I.Fit
open Strip (K phi)
open Wiener (X)
open Envelope Grid

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Local data at the real radius t. On the complex side the coefficient
sequence is taken for the increment divided by the parameter, in the
variable z = λ L / (2c). -/
structure ShellData (m : ℕ) (ω A t c C : ℝ) (F : X → Y) (T : ℕ → X → Y) : Prop where
  degree : ∀ n, DegreeLE m (T n)
  vanish : ∀ x, T 0 x = F 0
  limit : ∀ x, ‖x‖ ≤ 1 →
    Tendsto (fun n => F (t • pref (n+1) x)) atTop (𝓝 (F (t • x)))
  high : ∀ x, ‖x‖ ≤ 1 → ∀ i, c < t*size i →
    ‖inc (fun n => F (t • pref n x)) i‖ ≤
      t*(C*mass x i*phi ω A (min (size i : ℝ) (1/t)))
  low : ∀ x, ‖x‖ ≤ 1 → ∀ i, t*size i ≤ c →
    ∃ f : ℕ → Y, (∀ j, ‖f j‖ ≤ C*mass x i*phi ω A (size i)) ∧
      Tendsto (fun n => t • row n f (t*size i/(2*c))) atTop
        (𝓝 (inc (fun n => F (t • pref n x)) i)) ∧
      inc (fun n => T n (t • x)) i = t • row m f (t*size i/(2*c))

variable {ω A t c C : ℝ} {m N : ℕ} {F : X → Y} {T : ℕ → X → Y}

theorem fit_unit (hb : BddAbove (Set.range (K ω A))) (ht : 0 < t)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 ≤ C)
    (hN : t * size N ≤ c) (hN' : c < t * size (N+1))
    (s : ShellData m ω A t c C F T) (x : X) (hx : ‖x‖ ≤ 1) :
    ‖F (t • x) - T (N+1) (t • x)‖ ≤ (2*C/c^m)*(t*M m (K ω A) t) := by
  let U : ℕ → Y := fun n => T (min n (N+1)) (t • x)
  have hU : Tendsto (fun n => U (n+1)) atTop (𝓝 (T (N+1) (t • x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [U,min_eq_right (Nat.succ_le_succ hn)]
  have h0 : F (t • pref 0 x) = U 0 := by simp [show pref 0 x = 0 by rfl,U,s.vanish]
  have hm := M_nonneg hb ht m
  apply le_trans _ (mul_le_of_le_one_right
    (show 0 ≤ (2*C/c^m)*(t*M m (K ω A) t) by positivity) hx)
  apply telescope (F := fun n => F (t • pref n x)) (T := U) h0 (s.limit x hx) hU
  intro i
  rcases le_or_gt i N with hi|hi
  · have hl : t*size i ≤ c :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (size_mono hi)) ht.le).trans hN
    obtain ⟨f,hf,hs,hz⟩ := s.low x hx i hl
    have h : inc U i = inc (fun n => T n (t • x)) i := by
      simp only [inc,U,min_eq_left (Nat.succ_le_succ hi),min_eq_left (hi.trans (Nat.le_succ N))]
    rw [h]
    exact low_estimate hb ht hc hc' hC (mass_nonneg x i) (size_pos i) hl hf hs hz
  · have hh : c < t*size i :=
      hN'.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (size_mono hi)) ht.le)
    have h : inc U i = 0 := by
      have hi' : N+1 ≤ i := hi
      simp [inc,U,min_eq_right hi',min_eq_right (hi'.trans (Nat.le_succ i))]
    rw [h,sub_zero]
    exact high_estimate hb ht hc hc' hC (mass_nonneg x i) (size_pos i) hh (s.high x hx i hh) m

theorem fit_ball (hb : BddAbove (Set.range (K ω A))) (ht : 0 < t)
    (ht' : t ≤ c) (hc' : c ≤ 1) (hC : 0 ≤ C)
    (s : ShellData m ω A t c C F T) :
    ∃ N, t * size N ≤ c ∧ c < t * size (N+1) ∧ DegreeLE m (T (N+1)) ∧
      ∀ y, ‖y‖ ≤ t → ‖F y - T (N+1) y‖ ≤ (2*C/c^m)*(t*M m (K ω A) t) := by
  obtain ⟨N,hN,hN'⟩ := choose_cutoff ht ht'
  refine ⟨N,hN,hN',s.degree _,?_⟩
  intro y hy
  have hx : ‖t⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos ht]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa)
  have h := fit_unit hb ht (ht.trans_le ht') hc' hC hN hN' s _ hx
  rw [smul_inv_smul₀ ht.ne'] at h
  exact h

end KAM.I.Fit
