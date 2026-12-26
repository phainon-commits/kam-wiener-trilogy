import KAM.I.ShellRefine

/-! Conversion to polynomial Wiener weights at the limiting width. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton

def conversion (p : ℝ) := rate p (1/16)
def coarse (τ C r p : ℝ) := conversion p * (1/224) * K τ C r

variable {p L τ C r x m ω : ℝ} {F u v : Strip.Seq}

theorem conversion_pos (hp : 0 ≤ p) : 0 < conversion p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h,conversion,rate]
  · unfold conversion rate
    positivity

theorem weight_compare (hp : 0 ≤ p) (hL : 0 < L) (i : ℤ) (hi : i ≠ 0) :
    Wiener.weight p i ≤ conversion p * L^p * weight (radius L) i := by
  have hn : (1:ℝ) ≤ |(i:ℝ)| := by
    exact_mod_cast (show 1 ≤ |i| from Int.add_one_le_of_lt (abs_pos.mpr hi))
  rw [Wiener.weight,max_eq_right hn]
  refine (power_loss hp (radius_pos hL) i).trans_eq ?_
  unfold conversion rate radius
  rw [Real.div_rpow (by norm_num) hL.le,div_div_eq_mul_div]
  ring

theorem poly_weight (hp : 0 ≤ p) (hL : 0 < L) (hu : Mem (radius L) u) (hz : u 0 = 0) :
    Wiener.Mem (Wiener.weight p) u ∧
    Wiener.size (Wiener.weight p) u ≤ conversion p * L^p * size (radius L) u := by
  have h (i) : Wiener.weight p i * ‖u i‖ ≤ conversion p * L^p * mass (radius L) u i := by
    by_cases hi : i = 0
    · simp [hi,hz,mass]
    rw [mass,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_compare hp hL i hi) (norm_nonneg _)
  have hh := hu.summable.mul_left (conversion p * L^p)
  have hs := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (Wiener.weight_pos _ i).le (norm_nonneg _)) h hh
  exact ⟨hs,(hs.tsum_le_tsum h hh).trans_eq tsum_mul_left⟩

theorem Restart.coarse_le (h : Restart ω τ C r L x m F u v) (hL : 0 < L)
    (hp : 0 ≤ p) (hm : Mem (radius L) (v-u)) (hz : (v-u) 0 = 0) :
    Wiener.size (Wiener.weight p) (v-u) ≤ coarse τ C r p * x * m * L^(p+2*τ-r) := by
  have hc := conversion_pos hp
  refine ((poly_weight hp hL hm hz).2.trans
    (mul_le_mul_of_nonneg_left h.size_le (by positivity))).trans_eq ?_
  rw [coarse,delta,outlay,Real.rpow_sub hL,Real.rpow_add hL,Real.rpow_one,
    Real.rpow_sub hL,Real.rpow_add hL]
  field_simp

def refined (a r p : ℝ) :=
  conversion p * 120 * (twoCost a)^2 * (1/224:ℝ)^(-a) * bandCost r *
    ∑' i, Flux.envelope ((1/2:ℝ)^(-a)) i

theorem Restart.refined_le {a b V t : ℝ} (h : Restart ω τ C r L x m F u v)
    (hL : 1 ≤ L) (hp : 0 ≤ p) (hj : Mem (radius L) (v-u)) (hz : (v-u) 0 = 0)
    (hw : Irrational ω) (hm : TwoMajorant ω a b V t)
    (hb : 0 ≤ b) (ha : b ≤ a) (hv : 0 < V) (ht : 0 < t) :
    Wiener.size (Wiener.weight p) (v-u) ≤
      Shell.refined a r p * x * m * L^(p+a-r) * V * (1+(delta L/t)^b) := by
  have hl : 0 < L := by linarith
  have hh := h.price_le hL hw hm hb ha hv ht
  have hc := conversion_pos hp
  refine ((poly_weight hp hl hj hz).2.trans
    (mul_le_mul_of_nonneg_left hh (by positivity))).trans_eq ?_
  rw [price_sq a b hv ht (delta_pos hl),Shell.refined,err,Real.rpow_sub hl,Real.rpow_add hl,
    Real.rpow_neg hl.le r, show (delta L)^(-a) = (1/224:ℝ)^(-a) * L^a by
      rw [delta,Real.div_rpow (by norm_num) hl.le, Real.rpow_neg hl.le a,div_inv_eq_mul]]
  ring

end KAM.I.Shell
