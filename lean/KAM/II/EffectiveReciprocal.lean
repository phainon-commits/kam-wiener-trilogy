import KAM.II.EffectiveTaylor
import KAM.II.ActualColumn

/-! A finite geometric reciprocal and its mean on the computed argument. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip Newton

def geom (j : Strip.Seq) : ℕ → Strip.Seq :=
  Nat.rec (motive := fun _ => Strip.Seq) unit (fun _ a => unit - conv (j-unit) a)

theorem geom_zero (j : Strip.Seq) : geom j 0 = unit := rfl

theorem geom_succ (j : Strip.Seq) (n : ℕ) :
    geom j (n+1) = unit - conv (j-unit) (geom j n) := rfl

variable {ω ρ R : ℝ} {a b i j u v : Strip.Seq}

theorem geom_bound (hp : 0 ≤ ρ) (hj : Mem ρ j) (hs : size ρ (j-unit) ≤ 1/2) (n : ℕ) :
    Mem ρ (geom j n) ∧ size ρ (geom j n) ≤ 2 := by
  induction n with
  | zero => exact ⟨unit_mem _,by rw [geom_zero,unit_size];norm_num⟩
  | succ n ih =>
    rw [geom_succ]
    have h₁ := (hj.sub (unit_mem _)).1.product ih.1 hp
    have h₂ := (unit_mem ρ).sub h₁.1
    rw [unit_size] at h₂
    exact ⟨h₂.1,h₂.2.trans (by linarith [h₁.2,mul_le_mul hs ih.2 (size_nonneg _ _) (by norm_num)])⟩

theorem geom_gap (hp : 0 ≤ ρ) (hj : Mem ρ j) (hs : size ρ (j-unit) ≤ 1/2)
    (ha : Mem ρ a) (he : conv j a = unit) (hb : size ρ a ≤ 2) (n : ℕ) :
    size ρ (geom j n - a) ≤ 3 * (1/2:ℝ)^n := by
  have hx : unit - conv (j-unit) a = a := by
    rw [hj.sub_conv (unit_mem _) ha hp,he,unit,unit_conv,sub_sub_cancel]
  induction n with
  | zero =>
    rw [geom_zero,pow_zero,mul_one]
    exact ((unit_mem _).sub ha).2.trans (by rw [unit_size];linarith)
  | succ n ih =>
    have h₁ := (geom_bound hp hj hs n).1
    have h₂ := (hj.sub (unit_mem _)).1
    have eq : geom j (n+1) - a = -conv (geom j n - a) (j-unit) := by
      rw [geom_succ,h₁.sub_conv ha h₂ hp,conv_comm (geom j n),conv_comm a,neg_sub]
      conv_lhs => rhs;rw [← hx]
      abel
    rw [eq,size_neg,pow_succ,← mul_assoc]
    exact ((h₁.sub ha).1.product h₂ hp).2.trans
      (mul_le_mul ih hs (size_nonneg _ _) (by positivity))

theorem slope_close (hu : Mem ρ (D u)) (hv : Mem ρ (D v))
    (h₁ : size ρ (D u) ≤ 1/8) (h₂ : size ρ (D v) ≤ 1/8)
    (h : size ρ (D (u-v)) ≤ R) : Pair ρ 2 R (Newton.slope u) (Newton.slope v) := by
  refine ⟨mem_slope hu,mem_slope hv,((unit_mem _).add hu).2.trans ?_,
    ((unit_mem _).add hv).2.trans ?_,?_⟩
  · rw [unit_size];linarith
  · rw [unit_size];linarith
  rw [Newton.slope,Newton.slope,add_sub_add_left_eq_sub,
    show D u - D v = D (u-v) by funext k; simp [D,mul_sub]]
  exact h

theorem jac_small (ω : ℝ) (hp : 0 ≤ ρ) (hv : Mem ρ (D v)) (h₂ : size ρ (D v) ≤ 1/8) :
    size ρ (jacobi ω v-unit) ≤ 1/2 := by
  have h₀ : D 0 = 0 := map_zero (Coeff.diagonal mode)
  have h₃ := slope_close (R:=1/8) hv (show Mem ρ (D 0) by rw [h₀];exact mem_zero _)
    h₂ (by rw [h₀,size_zero];norm_num) (by rw [sub_zero];exact h₂)
  have he := (h₃.jacobi ω hp).gap
  rw [flat_jacobi] at he
  exact he.trans (by norm_num)

theorem geom_pair (hp : 0 ≤ ρ) (hj : Pair ρ 4 (4*R) j i)
    (hs : size ρ (j-unit) ≤ 1/2)
    (hb : Mem ρ b) (hb' : size ρ b ≤ 2) (hi : conv i b = unit) (n : ℕ) :
    Pair ρ 2 (3*(1/2:ℝ)^n + 16*R) (geom j n) b := by
  obtain ⟨a,ha,ha',he,_⟩ := reciprocal hp (hj.left.sub (unit_mem _)).1 hs
  rw [add_sub_cancel] at he
  have h₁ := hj.reciprocal hp ha hb ha' hb' he hi
  obtain ⟨hm,hu⟩ := geom_bound hp hj.left hs n
  refine ⟨hm,hb,hu,hb',?_⟩
  have hg := ((hm.sub ha).1.add (ha.sub hb).1).2
  rw [sub_add_sub_cancel] at hg
  exact hg.trans (add_le_add (geom_gap hp hj.left hs ha he ha' n) (h₁.gap.trans_eq (by ring)))

theorem mean_safe (hj : Pair ρ 2 R a b) (hb : size ρ (b-unit) ≤ 3/8) (hs : R ≤ 1/8) :
    1/2 ≤ ‖a 0‖ := by
  have hh := (hj.right.sub (unit_mem _)).1.mean_bound.trans hb
  rw [Pi.sub_apply,unit_at_zero,norm_sub_rev] at hh
  have hg := hj.mean.2.2
  rw [norm_sub_rev] at hg
  linarith [norm_sub_norm_le (1:ℂ) (b 0),norm_one (α:=ℂ),norm_sub_norm_le (b 0) (a 0)]

end KAM.II.Effective
