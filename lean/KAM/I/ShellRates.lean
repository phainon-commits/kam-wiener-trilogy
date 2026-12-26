import KAM.I.ShellSummable

/-! Entire last-shell estimates on both parameter sets. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton

def incrementAt (ω τ C r : ℝ) (n : ℕ) (f : Strip.Seq) (z θ : ℂ) :=
  last ω τ C r n f z θ - branch ω τ C r f z n

variable {ω τ γ C r p : ℝ} {f : Strip.Seq} {z θ : ℂ} {n : ℕ}

theorem Regime.change_mem (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z)
    (hc : ‖θ‖ ≤ 2) :
    let W := incrementAt ω τ C r n f z θ
    Mem (radius (level n)) W ∧ Mem (radius (level n)) (D W) ∧ W 0 = 0 := by
  have hu := (h.at_level d hz).1.solution
  have hv := (h.last d hz hc).1.solution
  have ht : radius (level n) ≤ radius (level n/2) :=
    div_le_div_of_nonneg_left (by norm_num) (half_pos (level_pos n)) (by linarith [level_pos n])
  exact ⟨(hv.mem.sub (hu.mem.restrict ht).1).1,
    by dsimp only [incrementAt,D]; rw [map_sub]; exact (hv.deriv.sub (hu.deriv.restrict ht).1).1,
    sub_eq_zero.mpr (hv.normalized.trans hu.normalized.symm)⟩

theorem Regime.change_strip (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z)
    (hc : ‖θ‖ ≤ 2) :
    let W := incrementAt ω τ C r n f z θ
    let L := level n
    size (radius L) W + L⁻¹ * size (radius L) (D W) ≤
      ((1/224 : ℝ)+1) * K τ C r * ‖z‖ * charge r n f * L^(2*τ-r) := by
  intro W L
  have hl : 0 < L := level_pos n
  have hh := (h.last d hz hc).2
  dsimp only [W,incrementAt,D]
  rw [map_sub]
  refine (add_le_add hh.size_le
    (mul_le_mul_of_nonneg_left hh.slope_le (inv_nonneg.mpr hl.le))).trans_eq ?_
  dsimp only [L,delta,outlay]
  rw [Real.rpow_sub (level_pos n), Real.rpow_add (level_pos n),Real.rpow_one,
    Real.rpow_sub (level_pos n)]
  have hn := level_pos n
  field_simp


theorem Regime.change_poly (h : Regime ω τ γ C r) (d : Data r f) (hz : Allowed τ C r n z)
    (hc : ‖θ‖ ≤ 2) (hp : 0 ≤ p) :
    let W := incrementAt ω τ C r n f z θ
    let L := level n
    Wiener.Mem (Wiener.weight p) W ∧
    Wiener.size (Wiener.weight p) W ≤ coarse τ C r p * ‖z‖ * charge r n f * L^(p+2*τ-r) := by
  obtain ⟨hm,_,h₀⟩ := h.change_mem d hz hc
  exact ⟨(poly_weight hp (level_pos n) hm h₀).1,
    (h.last d hz hc).2.coarse_le (level_pos n) hp hm h₀⟩

theorem Regime.change_refined {a b V t : ℝ} (h : Regime ω τ γ C r) (d : Data r f)
    (hz : Allowed τ C r n z) (hc : ‖θ‖ ≤ 2) (hp : 0 ≤ p)
    (hw : Irrational ω) (hm : TwoMajorant ω a b V t)
    (hb : 0 ≤ b) (ha : b ≤ a) (hv : 0 < V) (ht : 0 < t) :
    let W := incrementAt ω τ C r n f z θ
    let L := level n
    Wiener.size (Wiener.weight p) W ≤
      refined a r p * ‖z‖ * charge r n f * L^(p+a-r) * V * (1+(t*L)^(-b)) := by
  intro W L
  obtain ⟨hj,_,h₀⟩ := h.change_mem d hz hc
  have hh := (h.last d hz hc).2.refined_le (level_ge n) hp hj h₀ hw hm hb ha hv ht
  have hl : 0 < L := level_pos n
  have hs : 0 < delta L := delta_pos hl
  have h₁ : delta L/t ≤ (t*L)⁻¹ := by
    unfold delta
    field_simp
    norm_num
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left
  · rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity)]
    exact add_le_add_right (Real.rpow_le_rpow (by positivity) h₁ hb) _
  · exact nonneg_of_mul_nonneg_left
      ((tsum_nonneg fun k => mul_nonneg (Wiener.weight_pos p k).le
        (norm_nonneg (W k))).trans hh) (by change 0 < 1+(delta L/t)^b; positivity)

end KAM.I.Shell
