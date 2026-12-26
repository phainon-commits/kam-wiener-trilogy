import KAM.III.SharpLabelNear

/-! Relative control of the golden denominator even for varying positive labels. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

variable {v : CF.Pair ω} {Y x : ℝ} {a : ℕ} {l : ℤ}

theorem Room.golden_loss (h : Room v Y x) (ha : 0 < a) (hb : (a:ℝ) ≤ 3*Y) :
    (1-x)*|(l:ℝ)-(a:ℝ)*golden| ≤ |(l:ℝ)-(a:ℝ)*clusterTheta v| := by
  have hx := h.pos
  have hs := h.small
  have hq := v.Qpos
  have ha' := Nat.cast_pos (α:=ℝ) |>.mpr ha
  have hm : (a:ℝ) ≤ 3*(v.Q:ℝ)*x := by linarith only [hb,h.spaceY]
  have hh := pow_le_pow_left₀ ha'.le hm 2
  have hδ : 108*x^2 ≤ x := by nlinarith [mul_le_mul_of_nonneg_left hs hx.le]
  have hz : (a:ℝ)*(4/(v.Q:ℝ)^2) ≤ x*(1/(3*(a:ℝ))) := by
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_left hδ (sq_nonneg (v.Q:ℝ))]
  have h₁ := (mul_le_mul_of_nonneg_left h.gold ha'.le).trans
    (hz.trans (mul_le_mul_of_nonneg_left (golden_row_distance a ha l) hx.le))
  have ht : |(l:ℝ)-(a:ℝ)*golden| ≤ |(l:ℝ)-(a:ℝ)*clusterTheta v|+
      (a:ℝ)*|clusterTheta v-golden| := by
    have ht := abs_add_le ((l:ℝ)-(a:ℝ)*clusterTheta v) ((a:ℝ)*(clusterTheta v-golden))
    rw [abs_mul,abs_of_pos ha',show (l:ℝ)-(a:ℝ)*clusterTheta v+
      (a:ℝ)*(clusterTheta v-golden) = (l:ℝ)-(a:ℝ)*golden by ring] at ht
    exact ht
  linarith only [ht,h₁]

theorem small_ratio {A B : ℝ} (hp : 0 < x) (hs : x ≤ 1/1024) (hb : 0 ≤ B)
    (he : A*(1-x)*(1-x) ≤ B*(1+x)) : A ≤ B*(1+8*x) := by
  have hx : 0 < 1-x := by linarith
  have ht : 1+x ≤ (1+8*x)*(1-x)*(1-x) := by
    linarith only [mul_le_mul_of_nonneg_left hs hp.le,pow_nonneg hp.le 3,hp]
  apply (mul_le_mul_iff_left₀ hx).mp
  apply (mul_le_mul_iff_left₀ hx).mp
  exact he.trans ((mul_le_mul_of_nonneg_left ht hb).trans_eq (by ring))

theorem square_ratio (hp : 0 < x) (hs : x ≤ 1/1024) :
    (1+8*x)^2 ≤ 1+32*x := by
  linarith only [mul_le_mul_of_nonneg_left hs hp.le,hp]

end KAM.III.Sharp
