import KAM.II.TransferWeight

/-! The same normalized moment on a slope and on the reciprocal
Jacobi coefficient, with the constant term removed. -/
noncomputable section
namespace KAM.II.Transfer
open KAM.I KAM.I.Strip KAM.I.Newton
variable {ω ρ σ M N P L : ℝ} {u x y b : Strip.Seq}

theorem second_weight (i : ℤ) :
    (i:ℝ)^2 * mass ρ x i ≤ mass ρ (second x) i := by
  change _ ≤ weight ρ i * ‖mode i * (mode i * x i)‖
  rw [mass,norm_mul,norm_mul,norm_mode,← mul_assoc (2 * Real.pi * |(i:ℝ)|),← sq,
    mul_pow,sq_abs]
  have he : 1 ≤ (2 * Real.pi)^2 := one_le_pow₀ (by linarith [Real.two_le_pi])
  calc
    _ = weight ρ i * ((i:ℝ)^2 * ‖x i‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg _) he) (norm_nonneg _)) (weight_pos _ _).le

theorem from_second (hx : Mem ρ x) (hd : Mem ρ (second x)) (P : ℝ) :
    Total ρ P (2*size ρ x + (2/P^2) * size ρ (second x)) x := by
  have hh (i : ℤ) : W ρ P i * ‖x i‖ ≤
      2*mass ρ x i + (2/P^2)*mass ρ (second x) i := by
    rw [W_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (second_weight _) (by positivity)) _
  have hs := (hx.summable.mul_left 2).add (hd.summable.mul_left (2/P^2))
  have hm := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (W_pos _ _ _).le (norm_nonneg _)) hh hs
  refine ⟨hm,(hm.tsum_le_tsum hh hs).trans_eq ?_⟩
  rw [(hx.summable.mul_left 2).tsum_add (hd.summable.mul_left (2/P^2)),
    tsum_mul_left,tsum_mul_left]
  rfl

theorem total_shrink (hs : ρ < σ) (hx : Mem σ x) (P : ℝ) :
    ∃ M : ℝ, Total ρ P M x := by
  let δ := (σ-ρ)/2
  have hδ : 0 < δ := by unfold δ; linarith
  have hd := (((hx.derivative hδ).1).derivative hδ).1
  rw [show σ-δ-δ = ρ by unfold δ; ring] at hd
  exact ⟨_,from_second (hx.restrict hs.le).1 hd P⟩

theorem jacobi_extra (hr : 0 ≤ ρ) (h : Total ρ P M (D u)) (hm : M ≤ 1) (ω : ℝ) :
    ∃ p, Total ρ P (4*M) p ∧ jacobi ω u = unit+p := by
  let a := Newton.slope u
  have ha : Total ρ P 3 a := ((total_unit ρ P).add h).mono (by linarith)
  have ht := ha.translated ω
  let p := translate ω (D u) + conv (D u) (translate ω a)
  refine ⟨p,((h.translated ω).add (h.product ht hr)).mono (by linarith),?_⟩
  have ht0 : translate ω a = unit + translate ω (D u) := by
    funext k
    by_cases hk : k = 0
    · simp [a,hk,translate,wave,D,mode]
    · simp [a,hk,translate,Newton.slope,unit,spike]
  change conv (unit+D u) (translate ω a) = _
  rw [add_conv (weight_pos ρ) (weight_add hr) (unit_mem ρ).summable h.strip.1.summable
    ht.strip.1.summable,show conv unit (translate ω a) = translate ω a from unit_conv _,ht0]
  unfold p
  rw [ht0,add_assoc]

theorem jacobi_reciprocal (hr : 0 ≤ ρ) (h : Total ρ P M (D u)) (hm : M ≤ 1/8)
    (hs : ρ < σ) (hb : Mem σ b) (he : conv (jacobi ω u) b = unit) :
    Total ρ P 4 b ∧ Total ρ P (16*M) (b-unit) := by
  obtain ⟨p,hp,hj⟩ := jacobi_extra hr h (by linarith) ω
  obtain ⟨_,hm',_⟩ := total_shrink hs hb P
  let B := ∑' i, W ρ P i * ‖b i‖
  have ht : Total ρ P B b := ⟨hm',le_rfl⟩
  rw [hj,add_conv (weight_pos ρ) (weight_add hr) (unit_mem ρ).summable hp.strip.1.summable
    ht.strip.1.summable,show conv unit b = b from unit_conv _] at he
  have hd := (total_unit ρ P).add (hp.product ht hr).neg
  rw [← sub_eq_add_neg,show unit - conv p b = b from (sub_eq_of_eq_add he.symm)] at hd
  have h₀ : B ≤ 4 := by
    have h₁ : B ≤ 2+4*M*B := hd.2
    linarith [mul_le_mul_of_nonneg_right hm ht.nn]
  have ha := ht.mono h₀
  refine ⟨ha,?_⟩
  rw [show b-unit = - conv p b by rw [← he,sub_add_cancel_left]]
  exact (hp.product ha hr).neg.mono (by linarith)

end KAM.II.Transfer
