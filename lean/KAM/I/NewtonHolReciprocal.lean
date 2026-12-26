import KAM.I.NewtonHolFixed
import KAM.I.NewtonFlux

/-! Holomorphic dependence of the inverse of the slope product. -/
noncomputable section
namespace KAM.I.Newton
open Strip

variable {S : Set ℂ} {r : ℝ} {u b p : ℂ → Strip.Seq}

theorem hol_reciprocal (ho : IsOpen S) (hr : 0 < r)
    (hp : Hol S p) (hm : Bound S r (1/2) p)
    (hb : Bound S r 2 b) (hi : ∀ z ∈ S, conv (unit + p z) (b z) = unit) :
    Hol S b := by
  refine hol_fixed ho hr.le (by norm_num : (0:ℝ) ≤ 2)
    (fun z y => unit - conv (p z) y) ?_ hb ?_
  · intro g hg hg'
    have hh := hp.convolve hg ho hr hm hg'
    refine ⟨fun k => (differentiableOn_const (unit k)).sub (hh k),?_⟩
    intro z hz
    obtain ⟨hc,hc'⟩ := hm.convolve hg' hr.le z hz
    have hs := (unit_mem r).sub hc
    rw [unit_size] at hs
    exact ⟨hs.1,hs.2.trans (by linarith)⟩
  intro z hz y hy _
  obtain ⟨h₁,h₂⟩ := hm z hz
  have h₃ := (hb z hz).1
  have he := hi z hz
  rw [add_conv (weight_pos r) (weight_add hr.le) (unit_mem r).summable h₁.summable
    h₃.summable,show conv unit (b z) = b z from unit_conv _] at he
  have he' : b z - (unit - conv (p z) y) = -conv (b z-y) (p z) := by
    rw [h₃.sub_conv hy h₁ hr.le,conv_comm (b z),conv_comm y]
    calc
      _ = (unit - conv (p z) (b z)) - (unit - conv (p z) y) := by
        rw [show unit - conv (p z) (b z) = b z from sub_eq_iff_eq_add.mpr he.symm]
      _ = _ := by rw [sub_sub_sub_cancel_left,neg_sub]
  rw [he', size_neg, mul_comm (1/2:ℝ)]
  exact ((h₃.sub hy).1.product h₁ hr.le).2.trans
    (mul_le_mul_of_nonneg_left h₂ (size_nonneg _ _))

theorem Hol.derivative (h : Hol S u) : Hol S (fun z => D (u z)) :=
  fun i => (differentiableOn_const (mode i)).mul (h i)

theorem Hol.translated (h : Hol S u) (ω : ℝ) : Hol S (fun z => translate ω (u z)) :=
  fun i => (differentiableOn_const (wave i ω)).mul (h i)

theorem Hol.slopes (h : Hol S u) : Hol S (fun z => slope (u z)) :=
  fun i => (differentiableOn_const (unit i)).add (h.derivative i)

theorem slope_bound (h : Bound S r (1/16) (fun z => D (u z))) :
    Bound S r 2 (fun z => slope (u z)) := by
  intro z hz
  obtain ⟨hm,hb⟩ := h z hz
  have hs := ((unit_mem r).add hm).2
  rw [unit_size] at hs
  exact ⟨mem_slope hm,hs.trans (by linarith)⟩

theorem Bound.translate {M : ℝ} (h : Bound S r M u) (ω : ℝ) :
    Bound S r M (fun z => Strip.translate ω (u z)) := by
  intro z hz
  obtain ⟨hm,hb⟩ := h z hz
  have ht := hm.translate_bound ω
  exact ⟨ht.1,ht.2.trans_le hb⟩

theorem hol_jacobi_inverse {ω : ℝ} (ho : IsOpen S) (hr : 0 < r)
    (hu : Hol S u) (hd : Bound S r (1/16) (fun z => D (u z)))
    (hb : Bound S r 2 b) (hi : ∀ z ∈ S, conv (jacobi ω (u z)) (b z) = unit) :
    Hol S b := by
  let p := fun z => translate ω (D (u z)) + conv (D (u z)) (translate ω (slope (u z)))
  have ht := (slope_bound hd).translate ω
  have hc := hu.derivative.convolve (hu.slopes.translated ω) ho hr hd ht
  have hp : Hol S p := fun i => (hu.derivative.translated ω i).add (hc i)
  apply hol_reciprocal ho hr hp _ hb
  · intro z hz
    have hm := (hd z hz).1
    have he : translate ω (slope (u z)) = unit + translate ω (D (u z)) := by
      funext k
      by_cases h : k = 0
      · simp [slope, h, translate, wave, mode]
      · simp [slope, h, translate, unit, spike]
    have hj : jacobi ω (u z) = unit + p z := by
      change conv (unit + D (u z)) (translate ω (slope (u z))) = _
      rw [add_conv (weight_pos _) (weight_add hr.le) (unit_mem r).summable
        hm.summable (ht z hz).1.summable,
        show conv unit (translate ω (slope (u z))) = _ from unit_conv _]
      dsimp [p]
      rw [he,add_assoc]
    rw [← hj, hi z hz]
  · intro z hz
    obtain ⟨h₁,h₂⟩ := hd.translate ω z hz
    obtain ⟨h₃,h₄⟩ := hd.convolve ht hr.le z hz
    have h := h₁.add h₃
    exact ⟨h.1,h.2.trans (by linarith)⟩

end KAM.I.Newton
