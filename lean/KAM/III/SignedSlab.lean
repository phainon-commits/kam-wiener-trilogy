import KAM.III.SignedReciprocal
import KAM.III.PositiveTransition

noncomputable section
namespace KAM.III
open Finset Set KAM.I.Strip

theorem real_affine_defect {F d : ℝ → ℝ} {x G E : ℝ}
    (hF : ∀ t ∈ Icc x (x+1), HasDerivAt F (d t) t)
    (hE : ∀ t ∈ Icc x (x+1), |d t-G| ≤ E) :
    |F (x+1)-F x-G| ≤ E := by
  have h := (convex_Icc x (x+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => F t-G*(t-x)) (f' := fun t => d t-G) (C := E)
    (fun t ht => by
      have H := ((hF t ht).sub (((hasDerivAt_id t).sub_const x).const_mul G)).hasDerivWithinAt (s := Icc x (x+1))
      change HasDerivWithinAt (fun y => F y-G*(y-x)) (d t-G*1) (Icc x (x+1)) t at H
      simpa only [mul_one] using H)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hE t ht)
    (show x ∈ Icc x (x+1) from ⟨le_rfl, by linarith⟩)
    (show x+1 ∈ Icc x (x+1) from ⟨by linarith,le_rfl⟩)
  simp only [add_sub_cancel_left,sub_self,mul_one,mul_zero,sub_zero,
    Real.norm_eq_abs,abs_one] at h
  have hEq : F (x+1)-G-F x = F (x+1)-F x-G := by ring
  rwa [hEq] at h

theorem signedWave_step_defect {F d : ℝ → ℝ} {x G E : ℝ}
    (hF : ∀ t ∈ Icc x (x+1), HasDerivAt F (d t) t)
    (hE : ∀ t ∈ Icc x (x+1), |d t-G| ≤ E) :
    ‖signedWave (F (x+1))-signedWave G*signedWave (F x)‖ ≤ KAM.II.Packet.unitSlope*E := by
  have h := Positive.waveR_lipschitz G (F (x+1)-F x)
  change ‖signedWave (F (x+1)-F x)-signedWave G‖ ≤ _ at h
  have hw := signedWave_add (F (x+1)-F x) (F x)
  rw [sub_add_cancel] at hw
  rw [hw,← sub_mul,norm_mul,show ‖signedWave (F x)‖=1 from wave_real _ _,mul_one]
  exact h.trans (mul_le_mul_of_nonneg_left (real_affine_defect hF hE)
    (show 0 ≤ KAM.II.Packet.unitSlope by unfold KAM.II.Packet.unitSlope; positivity))

theorem signed_single_slab (a : ℕ → ℂ) (g f : ℕ → ℝ) (n : ℕ) {ε e : ℝ} {m : ℤ}
    (hε : 0 < ε) (ha : ∀ i ≤ n, ‖a i‖ ≤ 1)
    (hlo : ∀ i ≤ n, (m:ℝ)+ε ≤ g i) (hhi : ∀ i ≤ n, g i ≤ m+1-ε)
    (hg : (∀ i < n, g i ≤ g (i+1)) ∨ (∀ i < n, g (i+1) ≤ g i))
    (hstep : ∀ i < n, ‖signedWave (f (i+1))-signedWave (g i)*signedWave (f i)‖ ≤ e) :
    ‖∑ i ∈ range (n+1), a i*signedWave (f i)‖ ≤
      (5+∑ i ∈ range n, ‖a (i+1)-a i‖)/(4*ε) +
      e*(∑ i ∈ range n, ‖waveReciprocal (g i)‖) := by
  let q := fun i => signedWave (g i)
  let z := fun i => signedWave (f i)
  have hz (i : ℕ) (_ : i ≤ n+1) : ‖z i‖ ≤ 1 := le_of_eq (wave_real _ _)
  have hq (i : ℕ) (hi : i ≤ n) :=
    waveReciprocal_nonzeroBound hε (hlo i hi) (hhi i hi)
  let z' := fun i => if n+1=i then q n*z n else z i
  have hzi (i : ℕ) (hi : i ≤ n) : z' i=z i := if_neg (by omega)
  have hz' (i : ℕ) (hi : i ≤ n+1) : ‖z' i‖ ≤ 1 := by
    by_cases h : n+1=i
    · simp only [z',if_pos h,norm_mul]
      rw [show ‖q n‖=1 from wave_real _ _,one_mul]
      exact hz n (by omega)
    · simpa only [z',if_neg h] using hz i hi
  have hlast : phaseDefect z' q n = 0 := by
    rw [phaseDefect,hzi n le_rfl]
    simp [z']
  have hE : (∑ i ∈ range (n+1), ‖phaseDefect z' q i‖*‖reciprocalPhase q i‖) ≤
      e*(∑ i ∈ range n, ‖waveReciprocal (g i)‖) := by
    rw [sum_range_succ,hlast,norm_zero,zero_mul,add_zero,mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    unfold phaseDefect
    rw [hzi (i+1) hi',hzi i hi'.le]
    exact mul_le_mul_of_nonneg_right (hstep i hi') (norm_nonneg _)
  have hsum : (∑ i ∈ range (n+1), a i*z' i)=(∑ i ∈ range (n+1), a i*z i) := by
    exact sum_congr rfl fun i hi => by rw [hzi i (Nat.le_of_lt_succ (mem_range.mp hi))]
  have h := signed_abel_with_defect a q z' n (B := 1/(4*ε)) ha hz'
    (fun i hi => (hq i hi).1) (fun i hi => (hq i hi).2)
  rw [hsum] at h
  have hvar := waveReciprocal_grid_variation g n hε hlo hhi hg
  refine h.trans ((add_le_add (add_le_add_right hvar _) hE).trans ?_)
  have heps : 0 ≤ 1/(4*ε) := by positivity
  simp only [one_div] at heps
  simp only [div_eq_mul_inv,one_mul]
  nlinarith only [heps]

end KAM.III
