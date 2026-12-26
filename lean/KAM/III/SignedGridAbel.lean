import KAM.III.SignedGridCut

noncomputable section
namespace KAM.III
open Finset KAM.I.Strip

theorem signed_cut_abel (a : ℕ → ℂ) (g f : ℕ → ℝ) (n : ℕ) {ε e D : ℝ}
    (exit : ℕ → Prop) (hε : 0 < ε) (he : 0 ≤ e) (hD : 0 ≤ D)
    (ha : ∀ i ≤ n, ‖a i‖ ≤ 1)
    (hd : ∀ i ≤ n, ∀ j ≤ n, |g i-g j| ≤ D)
    (hg : MonotoneOn g (Set.Iic n) ∨ AntitoneOn g (Set.Iic n))
    (hstep : ∀ i < n, a i ≠ 0 → ¬ exit i →
      ‖signedWave (f (i+1))-signedWave (g i)*signedWave (f i)‖ ≤ e) :
    ‖∑ i ∈ range (n+1), a i*signedWave (f i)‖ ≤
      (2+(∑ i ∈ range n, ‖a (i+1)-a i‖)+4*(D+2)+
        2*((range n).filter (fun i => @decide (exit i) (Classical.propDecidable _))).card)/(4*ε) +
      e*(∑ i ∈ range (n+1), ‖cutReciprocal ε (g i)‖) +
      (((range (n+1)).filter fun i => err (g i) 1 < ε).card:ℝ) := by
  classical
  let B := 1/(4*ε)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let R := fun i => cutReciprocal ε (g i)
  let q := fun i => signedWave (g i)
  let z := fun i => signedWave (f i)
  let z' := fun i => if i=n+1 then q n*z n else z i
  let w := fun i => a i*R i
  let Good := fun i => ε ≤ err (g i) 1
  let aG := fun i => if Good i then a i else 0
  let aB := fun i => if Good i then 0 else a i
  have hR (i : ℕ) : ‖R i‖ ≤ B := cutReciprocal_norm hε
  have hzi (i : ℕ) (hi : i ≤ n) : z' i=z i := if_neg (by omega)
  have hzn (i : ℕ) : ‖z i‖=1 := wave_real _ _
  have hqn (i : ℕ) : ‖q i‖=1 := wave_real _ _
  have hz' (i : ℕ) : ‖z' i‖=1 := by
    dsimp only [z']
    split <;> simp only [norm_mul,hqn,hzn,mul_one]
  have hw (i : ℕ) (hi : i ≤ n) : ‖w i‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i hi)).trans (hR i)
  have hpoint (i : ℕ) : w i*(1-q i)=aG i := by
    by_cases h : Good i
    · simp only [w,R,cutReciprocal,if_pos h,aG,Good] at *
      have hq : q i ≠ 1 := by
        intro hq
        have hh : 4*ε ≤ chord (g i) 1 :=
          (mul_le_mul_of_nonneg_left h (by norm_num)).trans (chord_lower (g i) 1)
        change signedWave (g i)=1 at hq
        unfold chord symbol at hh
        change 4*ε ≤ ‖signedWave (g i)-1‖ at hh
        rw [hq,sub_self,norm_zero] at hh
        linarith
      rw [waveReciprocal,mul_assoc,show signedWave (g i)=q i from rfl,
        inv_mul_cancel₀ (sub_ne_zero.mpr hq.symm),mul_one]
    · have he' : ¬ ε ≤ err (g i) 1 := h
      simp only [w,R,cutReciprocal,if_neg he',mul_zero,zero_mul,aG,if_neg h]
  have hIdent : (∑ i ∈ range (n+1), aG i*z i) =
      w 0*z' 0-w n*z' (n+1)+(∑ i ∈ range n, (w (i+1)-w i)*z' (i+1))+
      ∑ i ∈ range (n+1), w i*phaseDefect z' q i := by
    rw [← signed_abel_identity,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← hzi i (Nat.le_of_lt_succ (mem_range.mp hi)),← hpoint]
    unfold phaseDefect
    ring
  have hEnd : ‖w 0*z' 0-w n*z' (n+1)‖ ≤ 2*B := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul,hz',mul_one]
    exact (add_le_add (hw 0 (Nat.zero_le _)) (hw n le_rfl)).trans_eq (by ring)
  have hVar : ‖∑ i ∈ range n, (w (i+1)-w i)*z' (i+1)‖ ≤
      B*(∑ i ∈ range n, ‖a (i+1)-a i‖) + (D+2)*(4*B) := by
    have H := cutReciprocal_grid_variation g n hε hD hd hg
    rw [mul_sum]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun i =>
      B*‖a (i+1)-a i‖+‖R (i+1)-R i‖) (fun i hi => ?_)).trans ?_)
    · have hi' := mem_range.mp hi
      rw [norm_mul,hz',mul_one]
      have hs : w (i+1)-w i=(a (i+1)-a i)*R (i+1)+a i*(R (i+1)-R i) := by dsimp [w]; ring
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,mul_comm B]
      exact add_le_add (mul_le_mul_of_nonneg_left (hR (i+1)) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (ha i hi'.le))
    · rw [sum_add_distrib]
      exact add_le_add_right H _
  have hLast : phaseDefect z' q n=0 := by
    rw [phaseDefect,hzi n le_rfl]
    simp only [z',if_true,sub_self]
  have hStepAll (i : ℕ) (hi : i < n) :
      ‖w i*phaseDefect z' q i‖ ≤ e*‖R i‖+(if exit i then 2*B else 0) := by
    rw [phaseDefect,hzi (i+1) hi,hzi i hi.le,norm_mul]
    by_cases hx : exit i
    · have hh : ‖z (i+1)-q i*z i‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_mul,hzn,hqn,hzn]
        norm_num
      refine (mul_le_mul (hw i hi.le) hh (norm_nonneg _) hB).trans ?_
      rw [if_pos hx]
      linarith [mul_nonneg he (norm_nonneg (R i))]
    · rw [if_neg hx,add_zero]
      by_cases hz : a i=0
      · rw [show w i=0 by simp [w,hz],norm_zero,zero_mul]
        exact mul_nonneg he (norm_nonneg _)
      · rw [mul_comm e]
        exact mul_le_mul (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha i hi.le))
          (hstep i hi hz hx) (norm_nonneg _) (norm_nonneg _)
  have hErr : ‖∑ i ∈ range (n+1), w i*phaseDefect z' q i‖ ≤
      e*(∑ i ∈ range (n+1), ‖R i‖)+
        2*B*(((range n).filter exit).card:ℝ) := by
    rw [sum_range_succ,hLast,mul_zero,add_zero]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i hi => hStepAll i (mem_range.mp hi))).trans ?_)
    rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,sum_range_succ]
    nlinarith only [mul_nonneg he (norm_nonneg (R n))]
  have hBad : ‖∑ i ∈ range (n+1), aB i*z i‖ ≤ (((range (n+1)).filter fun i => err (g i) 1 < ε).card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have H (i : ℕ) (hi : i ∈ range (n+1)) : ‖aB i*z i‖ ≤ (if err (g i) 1 < ε then (1:ℝ) else 0) := by
      rw [norm_mul,hzn,mul_one]
      by_cases hx : Good i
      · have he' : ¬ err (g i) 1 < ε := not_lt_of_ge hx
        simp only [aB,if_pos hx,norm_zero,if_neg he',le_rfl]
      · have he' : err (g i) 1 < ε := lt_of_not_ge hx
        simpa only [aB,if_neg hx,if_pos he'] using ha i (Nat.le_of_lt_succ (mem_range.mp hi))
    refine (sum_le_sum H).trans_eq ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hsum : (∑ i ∈ range (n+1), a i*z i)=
      (∑ i ∈ range (n+1), aG i*z i)+∑ i ∈ range (n+1), aB i*z i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : Good i <;> simp [aG,aB,h]
  change ‖∑ i ∈ range (n+1), a i*z i‖ ≤ _
  rw [hsum]
  refine (norm_add_le _ _).trans (add_le_add ?_ hBad)
  rw [hIdent]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hEnd hVar) hErr).trans_eq ?_))
  have hcard : ((range n).filter exit).card =
      ((range n).filter (fun i => @decide (exit i) (Classical.propDecidable _))).card := by
    congr 1
    ext i
    simp only [mem_filter,decide_eq_true_eq]
  rw [← hcard]
  dsimp [B,R]
  ring

end KAM.III
