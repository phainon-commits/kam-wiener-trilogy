import KAM.III.SharpLabelGolden

/-! One-sided sharp sine comparison on the retained labels. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

variable {v : CF.Pair ω} {Y x : ℝ} {a : ℕ} {i l : ℤ}

theorem Room.lower_chord (h : Room v Y x) (ha : 0 < a) (hb : (a:ℝ) ≤ 3*Y)
    (hi : i=(a:ℤ)*(v.Q:ℤ)+l*(v.q:ℤ)) (hn : round ((i:ℝ)*ω)=(a:ℤ)*v.P+l*v.p)
    (hd : v.Q*chord ω i ≤ Y) :
    2*Real.pi*|(l:ℝ)-(a:ℝ)*golden| ≤ chord ω i*v.Q*(1+8*x) := by
  have hq := v.Qpos
  have hp := v.qpos
  have hx := h.pos
  have hs := h.small
  have hc : 0 ≤ chord ω i := norm_nonneg _
  have he := (h.error hd).2
  have he₀ := err_nonneg ω i
  have ht : 1-x ≤ 1-3*(err ω i)^2 := by
    nlinarith only [pow_le_pow_left₀ he₀ he 2,mul_le_mul_of_nonneg_left hs hx.le,hx]
  have hδ : 0 ≤ 1-x := by linarith
  have hz := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*Real.pi*err ω i)).trans
    (chord_sine_lower ω i)
  have hg := h.golden_loss (l:=l) ha hb
  obtain ⟨ha₁,ha₂⟩ := clusterTheta_bounds v
  have hu : (v.Q:ℝ)+clusterTheta v*(v.q:ℝ) ≤ (v.Q:ℝ)*(1+x) := by
    linarith only [(mul_le_of_le_one_left hp.le ha₂.le).trans h.spaceP]
  have hd' := cluster_exact_distance v hi hn
  rw [eq_div_iff (by positivity),Int.cast_natCast] at hd'
  apply small_ratio hx hs (by positivity)
  have hl := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*Real.pi*(1-x))
  rw [← hd'] at hl
  have hh := mul_le_mul hz hu (by positivity) hc
  linarith only [hl,hh]

theorem Room.inverse (h : Room v Y x) (ha : 0 < a) (hb : (a:ℝ) ≤ 3*Y)
    (hi : i=(a:ℤ)*(v.Q:ℤ)+l*(v.q:ℤ)) (hn : round ((i:ℝ)*ω)=(a:ℤ)*v.P+l*v.p)
    (hd : v.Q*chord ω i ≤ Y) :
    4*Real.pi^2 * (chord ω i)⁻¹^2 ≤ (v.Q:ℝ)^2*higherWeight a l*(1+32*x) := by
  have hx := h.pos
  have hq := v.Qpos
  have hz := h.lower_chord ha hb hi hn hd
  have h₀ : 0 < |(l:ℝ)-(a:ℝ)*golden| := lt_of_lt_of_le (by positivity)
    (golden_row_distance a ha l)
  have hc : 0 < chord ω i := by
    have hh := lt_of_lt_of_le (by positivity : 0 < 2*Real.pi*|(l:ℝ)-(a:ℝ)*golden|) hz
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hh (by positivity)) hq.le
  have hb₀ : (l:ℝ)-(a:ℝ)*golden ≠ 0 := abs_pos.mp h₀
  apply le_trans _ (mul_le_mul_of_nonneg_left (square_ratio hx h.small)
    (by unfold higherWeight; positivity : 0 ≤ (v.Q:ℝ)^2*higherWeight a l))
  have hh := pow_le_pow_left₀ (by positivity) hz 2
  rw [mul_pow,sq_abs] at hh
  unfold higherWeight
  field_simp
  rw [le_div_iff₀ (sq_pos_of_ne_zero hb₀)]
  linarith only [hh]

end KAM.III.Sharp
