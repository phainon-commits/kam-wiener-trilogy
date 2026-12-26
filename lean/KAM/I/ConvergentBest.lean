import KAM.I.ConvergentPair

/-! Best approximation of the second kind, proved using the integer
coordinates in the basis of consecutive convergents. -/
noncomputable section
namespace KAM.I.CF
open KAM.I.Strip

variable {ω : ℝ} (u : Pair ω)

namespace Pair

theorem x_lower : 1 < (u.q+u.Q : ℝ) * u.x := by
  nlinarith only [u.det,mul_lt_mul_of_pos_left u.hyx u.qpos]

theorem x_upper : (u.Q:ℝ)*u.x < 1 := by linarith [u.det,mul_pos u.qpos u.hy]

theorem y_upper : (u.Q:ℝ)*u.y < 1 :=
  (mul_lt_mul_of_pos_left u.hyx u.Qpos).trans u.x_upper

theorem qx : (u.q:ℝ)*u.x < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u.hQ) u.xp.le) u.x_upper

theorem coords (k : ℕ) (r : ℤ) :
    let δ := (u.ε:ℝ)*(k*ω-r)
    ∃ a b : ℤ, (a:ℝ) = k*u.y + u.Q*δ ∧ (b:ℝ) = k*u.x - u.q*δ ∧
      (k:ℝ) = a*u.q + b*u.Q ∧ δ = a*u.x - b*u.y := by
  intro δ
  let a : ℤ := u.ε * (k*u.P-u.Q*r)
  let b : ℤ := u.ε * (u.q*r-k*u.p)
  have ha : (a:ℝ) = k*u.y + u.Q*δ := by
    unfold a δ
    rw [← u.right]
    push_cast
    ring
  have hb : (b:ℝ) = k*u.x - u.q*δ := by
    unfold b δ
    rw [← u.left]
    push_cast
    ring
  refine ⟨a,b,ha,hb,?_,?_⟩
  · rw [ha,hb]
    linear_combination -(k:ℝ) * u.det
  · rw [ha,hb]
    linear_combination -δ * u.det

theorem best {k : ℕ} (hk : 0 < k) (hkQ : k < u.Q) (r : ℤ) :
    u.x ≤ |(k:ℝ)*ω - r| := by
  by_contra! he
  let δ := (u.ε:ℝ)*(k*ω-r)
  have hd : |δ| < u.x := by unfold δ; rw [abs_mul,u.esign,one_mul]; exact he
  obtain ⟨hl,hr⟩ := abs_lt.mp hd
  obtain ⟨a,b,ha,hb,hk',hd'⟩ := u.coords k r
  change (a:ℝ) = k*u.y + u.Q*δ at ha
  change (b:ℝ) = k*u.x - u.q*δ at hb
  change δ = _ at hd'
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hku : (k:ℝ) < u.Q := by exact_mod_cast hkQ
  have ha0 : -1 < (a:ℝ) := by
    linarith only [ha,mul_lt_mul_of_pos_left hl u.Qpos,u.x_upper,mul_pos hk0 u.hy]
  have hb0 : -1 < (b:ℝ) := by
    linarith only [hb,mul_lt_mul_of_pos_left hr u.qpos,u.qx,mul_pos hk0 u.xp]
  have ha' : -1 < a := by exact_mod_cast ha0
  have hb' : -1 < b := by exact_mod_cast hb0
  have haN : 0 ≤ (a:ℝ) := by exact_mod_cast (show 0 ≤ a by omega)
  have hbZ : b = 0 := by
    by_contra hn
    have hbN : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    linarith only [hk',hku, mul_nonneg haN u.qpos.le,
      mul_le_mul_of_nonneg_right hbN u.Qpos.le]
  rw [hbZ,Int.cast_zero,zero_mul,sub_zero] at hd'
  have haZ : a ≠ 0 := by
    intro h
    rw [h,hbZ] at hk'
    simp at hk'
    omega
  have ha1 : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  exact hr.not_ge (hd'.symm ▸ (le_mul_of_one_le_left u.xp.le ha1))

theorem err_eq (h : u.q < u.Q) : err ω u.q = u.x := by
  rw [err,residue,Int.cast_natCast]
  refine le_antisymm ((round_le _ u.p).trans ?_) (u.best u.hq h _)
  have hx := congrArg abs u.left
  rw [abs_mul,u.esign,one_mul,abs_of_pos u.xp] at hx
  exact hx.le

theorem err_best (h : u.q < u.Q) {k : ℕ} (hk : 0 < k) (hb : k < u.Q) :
    err ω u.q ≤ err ω k := by
  rw [u.err_eq h, err, residue, Int.cast_natCast]
  exact u.best hk hb _

theorem chord_best (h : u.q < u.Q) {k : ℕ} (hk : 0 < k) (hb : k < u.Q) :
    chord ω u.q ≤ chord ω k := chord_mono (u.err_best h hk hb)

theorem chord_pair (h : u.q < u.Q) :
    2 ≤ u.Q * chord ω u.q ∧ u.Q * chord ω u.q ≤ 2 * Real.pi := by
  have ht : (u.q:ℝ)*u.x ≤ u.Q*u.x :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u.hQ) u.xp.le
  have hl := chord_lower ω u.q
  have hr := chord_upper ω u.q
  rw [u.err_eq h] at hl hr
  constructor
  · nlinarith only [ht,u.x_lower,mul_le_mul_of_nonneg_left hl u.Qpos.le]
  · nlinarith only [mul_le_mul_of_nonneg_left hr u.Qpos.le,
      mul_lt_mul_of_pos_left u.x_upper Real.pi_pos]

end Pair

theorem den_gt (hω : Irrational ω) (n : ℕ) : n < den hω (n+1) := by
  induction n with
  | zero => exact (pair hω 0).hq.trans (pair hω 0).hQ
  | succ n ih => exact Nat.lt_of_le_of_lt ih ((pair hω n).step_strict hω)

theorem bracket (hω : Irrational ω) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ, den hω n ≤ k ∧ k < den hω (n+1) := by
  have hex : ∃ n, k < den hω (n+1) := ⟨k, den_gt hω k⟩
  let n := Nat.find hex
  refine ⟨n,?_,Nat.find_spec hex⟩
  rcases hn : n with _|n'
  · simpa using hk
  · have h : n' < Nat.find hex := by change n' < n; omega
    exact le_of_not_gt (Nat.find_min hex h)

end KAM.I.CF
