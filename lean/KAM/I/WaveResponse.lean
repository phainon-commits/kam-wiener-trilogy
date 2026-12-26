import KAM.I.NewtonFlux
import KAM.I.PartitionTheorem

/-! Normalized linear response and the inverse of the product of slopes. -/
noncomputable section
namespace KAM.I.Strip

def centeredProduct (a w : Seq) : Seq := conv a w - (conv a w 0) • a

def JacobiResponse (ω : ℝ) (u b g : Seq) : Seq :=
  let z := solveMinus ω (conv (Newton.slope u) g)
  let w := solvePlus ω (adjusted b z)
  centeredProduct (Newton.slope u) w

variable {ρ ω : ℝ} {u a b f z w : Seq}

@[simp] theorem slope_zero (u : Seq) : Newton.slope u 0 = 1 := by
  simp [Newton.slope,D,mode]

@[simp] theorem JacobiResponse_zero (ω : ℝ) (u b f : Seq) :
    JacobiResponse ω u b f 0 = 0 := by
  simp [JacobiResponse,centeredProduct]

theorem centered_bound (hp : 0 ≤ ρ) (ha : Mem ρ a) (hs : size ρ a ≤ 2)
    (hw : Mem ρ w) :
    Mem ρ (centeredProduct a w) ∧ size ρ (centeredProduct a w) ≤ 6 * size ρ w := by
  obtain ⟨hr,hsr⟩ := ha.product hw hp
  obtain ⟨hm,hm'⟩ := ha.scale (conv a w 0)
  obtain ⟨hh,hb⟩ := hr.sub hm
  have hu := hsr.trans (mul_le_mul_of_nonneg_right hs (size_nonneg _ _))
  have he := mul_le_mul_of_nonneg_left hs (norm_nonneg (conv a w 0))
  rw [hm'] at hb
  exact ⟨hh,hb.trans (by linarith [hr.mean_bound])⟩

theorem slope_size (hd : Mem ρ (D u)) (hs : size ρ (D u) ≤ 1/16) :
    size ρ (Newton.slope u) ≤ 2 := by
  have hh := ((unit_mem _).add hd).2
  rw [unit_size] at hh
  exact hh.trans (by linarith)

theorem slope_reciprocal_small (ω : ℝ) (hp : 0 ≤ ρ) (hd : Mem ρ (D u))
    (hs : size ρ (D u) ≤ 1/16) :
    ∃ b, Mem ρ b ∧ size ρ b ≤ 2 ∧ conv (Newton.jacobi ω u) b = unit ∧
      1/2 ≤ ‖b 0‖ ∧ size ρ (b-unit) ≤ 6 * size ρ (D u) := by
  let a := Newton.slope u
  have ha : Mem ρ a := Newton.mem_slope hd
  have hu := unit_mem ρ
  obtain ⟨ht,ht'⟩ := ha.translate_bound ω
  obtain ⟨hm,hm'⟩ := hd.translate_bound ω
  have ht0 : translate ω a = unit + translate ω (D u) := by
    funext k
    by_cases h : k = 0
    · simp [a,h,translate,wave,D,mode]
    · simp [a,h,translate,Newton.slope,unit,spike]
  let p := translate ω (D u) + conv (D u) (translate ω a)
  obtain ⟨hc,hc'⟩ := hd.product ht hp
  obtain ⟨hx,hx'⟩ := hm.add hc
  have hb : size ρ p ≤ 3 * size ρ (D u) := by
    rw [hm'] at hx'
    rw [ht'] at hc'
    have hs' : size ρ a ≤ 2 := slope_size hd hs
    have hh := mul_le_mul_of_nonneg_left hs' (size_nonneg ρ (D u))
    exact hx'.trans (by linarith)
  have he : Newton.jacobi ω u = unit + p := by
    change conv (unit+D u) (translate ω a) = _
    rw [add_conv (weight_pos ρ) (weight_add hp) hu.summable hd.summable ht.summable,
      show conv unit (translate ω a) = translate ω a from unit_conv _, ht0]
    unfold p
    rw [ht0,add_assoc]
  obtain ⟨b,h₁,h₂,h₃,h₄,h₅⟩ := reciprocal hp hx (show size ρ p ≤ 1/2 by linarith)
  rw [he]
  refine ⟨b,h₁,h₂,h₃,?_,?_⟩
  · exact le_trans (by change 1/2 ≤ 1-2*size ρ p; linarith) h₅
  · exact h₄.trans (by change 2 * size ρ p ≤ _; linarith)

end KAM.I.Strip
