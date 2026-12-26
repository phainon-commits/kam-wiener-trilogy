import KAM.II.TransferCross
import KAM.II.WindowCost
import KAM.II.PacketRange

/-! Arithmetic estimates with exponential damping. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip
variable {ω M C : ℝ} {P Q L : ℕ} {F : Strip.Seq} {d : ℤ → ℝ}


def tiny (L : ℕ) := (1/1024:ℝ)/L

def Damping (ω σ J : ℝ) := ∀ t : Finset ℤ, ∑ i ∈ t, (damp ω σ i)^2 ≤ J^2

theorem prefix_block {A : ℝ} (ha : 0 ≤ A) (hL : 0 < L)
    (h : PrefixMajorant ω L M A) :
    BlockBound ω A L (M^2 * 2^A) Set.univ := by
  intro j s _ hs
  let B := (j+1)*L
  have hb : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by unfold B; positivity)
  have ht : s ⊆ Wiener.indices B := by
    intro i hi
    rw [Wiener.mem_indices,← Nat.cast_le (α := ℝ),← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    simpa only [B,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hs i hi
  have h₀ : 0 < (L:ℝ) := by positivity
  have hj : 1+(B:ℝ)/L ≤ 2*((j:ℝ)+1) := by
    rw [show (B:ℝ) = ((j:ℝ)+1)*L by simp [B],mul_div_cancel_right₀ _ h₀.ne']
    linarith [(Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
  apply (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans
  apply (h B hb).trans
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hj ha) (sq_nonneg _)
def dampCost (A γ : ℝ) :=
  Real.sqrt ((prefixCost γ)^2 * 2 * 2^A * decayCost A (1/1024))

theorem dampCost_pos {A : ℝ} (h : 0 ≤ A) (γ : ℝ) : 0 < dampCost A γ := by
  have h₁ := prefixCost_pos γ
  have h₂ := decayCost_pos h (by norm_num : (0:ℝ) < 1/1024)
  unfold dampCost
  positivity

theorem actual_damping {τ γ r s : ℝ} {N : ℕ} {w : Window ω N}
    (a : Assumptions ω τ γ r s) (hr : w.InRange (r-s) L) :
    Damping ω (tiny L) (dampCost (r-s) γ * w.Q) := by
  have ha : 0 ≤ r-s := by linarith [a.weight]
  have hl := Nat.zero_lt_of_lt hr.high
  have hc := decayCost_pos ha (by norm_num : (0:ℝ) < 1/1024)
  have hb := w.budget_pos a (show (0:ℝ) < L by positivity)
  have he : w.budget τ (r-s) L ≤ 2*(w.Q:ℝ)^2 :=
    (min_le_right _ _).trans (by linarith [hr.tail])
  intro t
  have hu := (prefix_block ha hl (w.majorant a (by positivity))).damped ha
    (by norm_num : (0:ℝ) < 1/1024) (by positivity) (by positivity) le_rfl t (fun _ _ => trivial)
  apply hu.trans
  rw [dampCost,mul_pow,Real.sq_sqrt hb.le,mul_pow,Real.sq_sqrt (by positivity)]
  apply le_trans (b := (prefixCost γ)^2 * (2*(w.Q:ℝ)^2) * 2^(r-s) * decayCost (r-s) (1/1024))
  · gcongr
  exact le_of_eq (by ring)
variable {σ J : ℝ}

theorem Damping.row (h : Damping ω σ J) (hj : 0 < J) (i : ℤ) :
    damp ω σ i ≤ J := by
  have he := h {i}
  rw [Finset.sum_singleton] at he
  exact le_of_sq_le_sq he hj.le

theorem Damping.shift (h : Damping ω σ J) (hj : 0 < J) (s : Finset ℤ) (j : ℤ) :
    ∑ i ∈ s, damp ω σ i*damp ω σ (i+j) ≤ J^2 := by
  have hh : ∑ i ∈ s, damp ω σ (i+j)^2 ≤ J^2 := by
    have ht := h (s.image (fun i => i+j))
    rw [Finset.sum_image (by intro i _ k _ he; exact add_right_cancel he)] at ht
    exact ht
  simpa only [mul_one,sq] using product_sum (M := 1) hj hj s
    (damp ω σ) (fun i => damp ω σ (i+j)) (fun _ => 1) (fun _ => zero_le_one)
    (by simpa only [mul_one] using h s) (by simpa only [mul_one] using hh)

end KAM.II.Transfer
