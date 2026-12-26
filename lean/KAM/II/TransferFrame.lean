import KAM.II.TransferCore
import KAM.II.TransferDamp

/-! A common collection of estimates for a pair of shifted inverse
symbols. The source is the differentiated transport, with no input
weight applied yet. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω J M C ρ : ℝ} {P Q L : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ}

structure Frame (ω : ℝ) (P Q L : ℕ) (J M C : ℝ) (F B : Strip.Seq) (d : ℤ → ℝ) : Prop where
  p : 0 < P
  q : 0 < Q
  l : 0 < L
  hj : 0 < J
  hc : 0 < C
  realmem : Mem 0 F
  res : ResidueBound P F M
  costs : ResidueCost ω P Q L C d
  damped : Damping ω (tiny L) (J * Q)
  center : ∀ i : ℤ, |(i:ℝ)-L| ≤ (L:ℝ)/10 →
    ‖F i‖ ≤ 2*‖B i‖ ∧ ‖B i‖ ≤ 2*‖F i‖
  tail : ∀ i : ℤ, mass (thin L) B i ≤ sourceCost ∧
    ((L:ℝ)/10 < |(i:ℝ)-L| → mass (thin L) B i ≤ sourceCost*((P:ℝ)/L)^2)

abbrev mainShift (L : ℕ) (i j : ℤ) : Prop :=
  |(i:ℝ)-L| ≤ (L:ℝ)/10 ∧ |(↑(i+j:ℤ):ℝ)-L| ≤ (L:ℝ)/4

theorem tiny_pos (hl : 0 < L) : 0 < tiny L := by unfold tiny; positivity

theorem thin_eq (L : ℕ) : thin L = 4 * tiny L := by unfold thin tiny; ring

theorem short_cost (hl : 0 < L) {i : ℤ} (hi : |(i:ℝ)-L| ≤ (L:ℝ)/4) :
    weight (tiny L) i ≤ Real.exp (4*Real.pi) := by
  have h : (0:ℝ) < L := by positivity
  apply central_weight (tiny_pos hl).le
  · unfold tiny
    rw [div_mul_cancel₀ _ h.ne']
    norm_num
  rw [abs_le] at hi ⊢
  constructor <;> linarith

theorem weight_shift (hl : 0 < L) (i j : ℤ) :
    weight (tiny L) (i+j) ≤
      weight (-(tiny L)) i * weight (-(tiny L)) (i+j) * weight (thin L) i * weight (thin L) j := by
  have hp := tiny_pos hl
  have hm := mul_le_mul_of_nonneg_left (weight_add (show 0 ≤ tiny L+tiny L by linarith) i j)
    (weight_pos (-(tiny L)) (i+j)).le
  rw [← weight_split,show -tiny L+(tiny L+tiny L) = tiny L by ring] at hm
  refine hm.trans ?_
  have h₁ := weight_mono (show tiny L+tiny L ≤ -tiny L+thin L by rw [thin_eq]; linarith) i
  have h₂ := weight_mono (show tiny L+tiny L ≤ thin L by rw [thin_eq]; linarith) j
  rw [weight_split (-(tiny L))] at h₁
  apply (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (weight_pos _ _).le
    (mul_nonneg (weight_pos _ _).le (weight_pos _ _).le)) (weight_pos _ _).le).trans
  apply le_of_eq
  ring

theorem extra_move (hp : 0 < P) (hl : 0 < L) {j : ℤ} (hj : (L:ℝ)/10 ≤ |(j:ℝ)|) :
    1 ≤ 100 * ((P:ℝ)/L)^2 * extra P j := by
  have he := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ L/10) hj 2
  rw [sq_abs] at he
  unfold extra
  rw [div_pow,div_pow]
  field_simp
  linarith [sq_nonneg (P:ℝ),sq_nonneg (j:ℝ)]

namespace Frame
variable (h : Frame ω P Q L J M C F B d)
include h

theorem omitted {i j : ℤ} (hi : ¬ mainShift L i j) :
    mass (thin L) B i ≤ 100*sourceCost*((P:ℝ)/L)^2*extra P j := by
  have hm := (h.tail i).1
  by_cases he : |(i:ℝ)-L| ≤ (L:ℝ)/10
  · have hn := lt_of_not_ge (fun hh => hi (And.intro he hh))
    have hj : (L:ℝ)/10 ≤ |(j:ℝ)| := by
      rw [Int.cast_add,add_sub_right_comm] at hn
      linarith [abs_add_le ((i:ℝ)-L) j,Nat.cast_nonneg (α:=ℝ) L]
    exact (hm.trans (le_mul_of_one_le_right sourceCost_pos.le
      (extra_move h.p h.l hj))).trans_eq (by ring)
  apply ((h.tail i).2 (lt_of_not_ge he)).trans
  have hv := mul_le_mul_of_nonneg_left (extra_ge P j)
    (mul_nonneg sourceCost_pos.le (sq_nonneg ((P:ℝ)/L)))
  linarith only [hv,mul_nonneg sourceCost_pos.le (sq_nonneg ((P:ℝ)/L))]

end Frame
end KAM.II.Transfer
