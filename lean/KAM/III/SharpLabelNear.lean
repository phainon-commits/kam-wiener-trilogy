import KAM.III.SharpLabelScale

/-! Turning the nearest-integer pair into two small lattice coordinates. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

variable {v : CF.Pair ω} {Y x : ℝ} {i a l : ℤ}

theorem Room.error (h : Room v Y x) (hd : v.Q*chord ω i ≤ Y) :
    v.Q * err ω i ≤ Y/4 ∧ err ω i ≤ x := by
  have hp := v.Qpos
  have ht := mul_le_mul_of_nonneg_left (chord_lower ω i) hp.le
  have he : v.Q * err ω i ≤ Y/4 := by linarith only [ht,hd]
  exact ⟨he,(mul_le_mul_iff_right₀ hp).mp
    (he.trans (by linarith only [h.spaceY,h.y]))⟩

theorem Room.linear_error (h : Room v Y x)
    (hi : i=a*(v.Q:ℤ)+l*(v.q:ℤ)) (hn : round ((i:ℝ)*ω)=a*v.P+l*v.p)
    (hd : v.Q*chord ω i ≤ Y) :
    |(l:ℝ)-(a:ℝ)*clusterTheta v| ≤ Y := by
  obtain ⟨hθ,hθ'⟩ := clusterTheta_bounds v
  have hq := v.qpos
  have hp := v.Qpos
  have hs := mul_le_of_le_one_left hq.le hθ'.le
  have hx := (h.error hd).1
  have he := cluster_exact_distance v hi hn
  rw [eq_div_iff (by positivity)] at he
  rw [← he]
  have hh := mul_le_mul_of_nonneg_left (hs.trans h.qle) (err_nonneg ω i)
  linarith only [hh,hx,h.y]

theorem Room.label_size (h : Room v Y x)
    (hi : i=a*(v.Q:ℤ)+l*(v.q:ℤ))
    (hj : (v.Q:ℝ)/10 ≤ (i:ℝ)) (hk : (i:ℝ) ≤ 2*v.Q*Y)
    (hd : |(l:ℝ)-(a:ℝ)*clusterTheta v| ≤ Y) :
    0 < a ∧ (a:ℝ) ≤ 3*Y ∧ |(l:ℝ)| ≤ 4*Y ∧ |(i:ℝ)-a*v.Q| ≤ x*v.Q := by
  have hp := v.Qpos
  have hq := v.qpos
  have hy := h.y
  have hδ := h.small
  have hspace := h.space
  have hi' : (i:ℝ)=a*(v.Q:ℝ)+l*(v.q:ℝ) := by exact_mod_cast hi
  obtain ⟨hθ,hθ'⟩ := clusterTheta_bounds v
  have hlo := (abs_le.mp hd).1
  have hup := (abs_le.mp hd).2
  have hyq : 0 < (v.q:ℝ)*Y := mul_pos hq (by linarith)
  have hv := mul_le_mul_of_nonneg_left hδ hp.le
  have ha : 0 < (a:ℝ) := by
    by_contra! h
    have ha := mul_nonpos_of_nonpos_of_nonneg h hp.le
    have hn := mul_nonpos_of_nonpos_of_nonneg h hθ.le
    have hh := mul_le_mul_of_nonneg_right (by linarith : (l:ℝ) ≤ Y) hq.le
    linarith only [ha,hh,hi',hj,hv,hspace,hp]
  have hb : (a:ℝ) ≤ 3*Y := by
    have hh := mul_le_mul_of_nonneg_right
      (by linarith [mul_nonneg ha.le hθ.le] : -Y ≤ (l:ℝ)) hq.le
    apply (mul_le_mul_iff_left₀ hp).mp
    have ht := mul_le_mul_of_nonneg_left hy hp.le
    linarith only [hi',hh,hk,hv,hspace,hp,ht]
  have hc : |(l:ℝ)| ≤ 4*Y := by
    obtain hh := mul_le_of_le_one_right ha.le hθ'.le
    exact abs_le.mpr ⟨by linarith [mul_nonneg ha.le hθ.le],by linarith⟩
  refine ⟨by exact_mod_cast ha,hb,hc,?_⟩
  rw [hi',add_sub_cancel_left,abs_mul,abs_of_pos hq]
  exact (mul_le_mul_of_nonneg_right hc hq.le).trans (by linarith only [hyq,hspace])

end KAM.III.Sharp
