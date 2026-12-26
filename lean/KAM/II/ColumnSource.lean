import KAM.II.ColumnMultiplier

/-! Norm bounds on the composed forcing use the height of the real
lift. There is no dependence on the size of its real displacement. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)


variable {ρ ρ' M N V W ω τ γ C r σ J : ℝ} {x y a b : Strip.Seq}

variable {F G H u v : Strip.Seq} {L : ℝ}

theorem source_sup (h : Solution ω ρ F u) (hu : RealSeq u)
    (hp : 0 < ρ) (hρ : 2*ρ ≤ 1/L) (hl : 0 < L) (hH : Force H) :
    Mem ρ (compose H u) ∧ SupBound ρ (size (2/L) H) (compose H u) := by
  refine ⟨(compose_bound h.mem hp.le (hH.1 _)).1,?_⟩
  intro z hz
  rw [eval_compose h.mem (hH.1 _) hz.le]
  exact (hH.1 (2/L)).eval_bound ((Shell.real_height h hu hz).trans
    ((by linarith : 2 * |z.im| ≤ 1/L).trans (div_le_div_of_nonneg_right (by norm_num) hl.le)))

theorem source_pair (h : Solution ω ρ F u) (k : Solution ω ρ G v) (hu : RealSeq u)
    (hv : RealSeq v) (hp : 0 < ρ) (hρ : 2*ρ ≤ 1/L) (hl : 0 < L) (hH : Force H) :
    SupPair ρ (size (2/L) H) (L * size (2/L) H * size ρ (u-v))
      (compose H u) (compose H v) := by
  obtain ⟨hx,hx'⟩ := source_sup h hu hp hρ hl hH
  obtain ⟨hy,hy'⟩ := source_sup k hv hp hρ hl hH
  refine ⟨hx,hy,hx',hy',?_⟩
  intro z hz
  rw [hx.eval_sub hy hz.le,eval_compose h.mem (hH.1 _) hz.le,
    eval_compose k.mem (hH.1 _) hz.le]
  have hh : 2*|z.im| ≤ 1/L := by linarith
  have h₁ : Newton.lift u z ∈ tube (1/L) := (Shell.real_height h hu hz).trans hh
  have h₂ : Newton.lift v z ∈ tube (1/L) := (Shell.real_height k hv hz).trans hh
  have h₃ : ∀ w ∈ tube (1/L), HasDerivAt (eval H) (eval (D H) w) w := by
    intro w hw
    exact (hH.1 (2/L)).hasDeriv (lt_of_le_of_lt hw (div_lt_div_of_pos_right (by norm_num) hl))
  have h₄ : ∀ w ∈ tube (1/L), ‖eval (D H) w‖ ≤ L * size (2/L) H := by
    intro w hw
    have hd := (hH.1 (2/L)).derivative (one_div_pos.mpr hl)
    rw [show 2/L - 1/L = 1/L by ring,show (1/L)⁻¹ = L by rw [one_div,inv_inv]] at hd
    exact (hd.1.eval_bound hw).trans hd.2
  apply (increment (tube_convex _) h₃ h₄ h₂ h₁).trans
  unfold Newton.lift
  rw [add_sub_add_left_eq_sub,← h.mem.eval_sub k.mem hz.le]
  exact mul_le_mul_of_nonneg_left ((h.mem.sub k.mem).1.eval_bound hz.le)
    (mul_nonneg hl.le (size_nonneg _ _))

end KAM.II
