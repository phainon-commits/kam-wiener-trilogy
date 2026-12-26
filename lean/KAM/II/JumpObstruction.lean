import KAM.II.JumpIsolated
import KAM.II.ClassThreshold
import KAM.II.FixedCross

noncomputable section
namespace KAM.II.Jump
open I I.Strip Filter

def crossFactor (A : ℝ) : ℝ := (((1/2:ℝ)^A)/4)^(1/(A+2))

theorem crossFactor_pos (A : ℝ) : 0 < crossFactor A := by unfold crossFactor; positivity

theorem cross_lower {ω β A : ℝ} (hw : Irrational ω) (hA : 0 ≤ A)
    (hb : BddAbove (Set.range (K ω A))) (n : ℕ)
    (hQ : (Fixed.P hw n)^β/2 ≤ Fixed.Q hw n)
    (hS : Fixed.star hw A n ≤ 4*(Fixed.Q hw n)^(2-A)) :
    crossFactor A*(Fixed.P hw n)^(ClassTest.cross β A) ≤ Fixed.cross hw A n := by
  let p := Fixed.P hw n
  let q := Fixed.Q hw n
  let S := Fixed.star hw A n
  have hp : 0 < p := Fixed.Ppos hw n
  have hq : 0 < q := Fixed.Qpos hw n
  have hS' : 0 < S := Fixed.star_pos hw hb n
  have hQ' : (1/2:ℝ)*p^β ≤ q := (by linarith : (1/2:ℝ)*p^β ≤ p^β/2).trans hQ
  have hP : (1/2:ℝ)^A*p^(β*A) ≤ q^A := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (1/2:ℝ)*p^β) hQ' hA
    rwa [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le] at h
  have hbase : ((1/2:ℝ)^A/4)*p^(2+β*A) ≤ (p*q)^2/S := by
    apply (le_div_iff₀ hS').2
    calc
      _ ≤ (((1/2:ℝ)^A/4)*p^(2+β*A))*(4*q^(2-A)) := by gcongr
      _ = p^2*(((1/2:ℝ)^A*p^(β*A))*q^(2-A)) := by
        rw [Real.rpow_add hp,Real.rpow_two]
        ring
      _ ≤ p^2*(q^A*q^(2-A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hq.le _))
          (sq_nonneg _)
      _ = _ := by
        rw [← Real.rpow_add hq,show A+(2-A)=2 by ring,Real.rpow_two,mul_pow]
  have he : 0 ≤ (1/(A+2):ℝ) := by positivity
  have hR := Real.rpow_le_rpow (by positivity : 0 ≤ ((1/2:ℝ)^A/4)*p^(2+β*A)) hbase he
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le] at hR
  have hα : (2+β*A)*(1/(A+2)) = ClassTest.cross β A := by
    unfold ClassTest.cross
    ring
  rw [hα] at hR
  exact hR

theorem budget_lower {ω β r : ℝ} (hw : Irrational ω) (n : ℕ)
    (hQ : (Fixed.P hw n)^β/2 ≤ Fixed.Q hw n) :
    (1/4:ℝ)*(Fixed.P hw n)^(1-ClassTest.slack β r) ≤ Fixed.T hw r n := by
  let p := Fixed.P hw n
  let q := Fixed.Q hw n
  have hp : 0 < p := Fixed.Ppos hw n
  change (1/4:ℝ)*p^(1-ClassTest.slack β r) ≤ Fixed.T hw r n
  by_cases h : 2-r+2*β ≤ 0
  · have hη : ClassTest.slack β r = 1 := min_eq_left (by linarith)
    rw [hη,sub_self,Real.rpow_zero,mul_one]
    exact (by norm_num : (1/4:ℝ) ≤ 1).trans (Fixed.Tge hw r n)
  · have hη : ClassTest.slack β r = r-2*β-1 := min_eq_right (by linarith)
    rw [hη]
    apply le_trans _ (Fixed.D_le_T hw r n)
    have hQ' := pow_le_pow_left₀ (by positivity : 0 ≤ p^β/2) hQ 2
    change (1/4:ℝ)*p^(1-(r-2*β-1)) ≤ p^(2-r)*q^2
    calc
      _ = p^(2-r)*(p^β/2)^2 := by
        rw [div_pow,pow_two (p^β),← Real.rpow_add hp,← mul_div_assoc,← Real.rpow_add hp]
        rw [show (2-r+(β+β)) = 1-(r-2*β-1) by ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ' (Real.rpow_nonneg hp.le _)

theorem dioph_enlarge {ω β τ γ : ℝ} (hd : dioph ω β γ) (h : β ≤ τ) :
    dioph ω τ γ := by
  intro k hk
  have he : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  exact (hd k hk).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le he h) (norm_nonneg _))

theorem class_obstruction {τ r s : ℝ} (ht : 1 ≤ τ) (hr : 2*τ+1 ≤ r)
    (hs : 0 ≤ s) (ha : 2*τ ≤ r-s) (hf : ¬ClassTest.criterion τ r s) :
    ∃ ω : ℝ, ∃ h : Assumptions ω τ 1 r s, ¬Fixed.test h.irr (r-s) r := by
  let A := r-s
  have hA : 0 ≤ A := by unfold A; linarith
  obtain ⟨β,hβ,hβτ,hβA,hβC,_⟩ := ClassTest.strict_witness ht hr ha hf
  obtain ⟨ω,hw,_,_,hdioph,_,hJ⟩ := isolated_jumps β A hβ hβA
  let h : Assumptions ω τ 1 r s :=
    ⟨hw,ht,by norm_num,dioph_enlarge hdioph hβτ.le,hr,hs,ha⟩
  refine ⟨ω,h,?_⟩
  intro htest
  change Fixed.test hw A r at htest
  obtain ⟨B,hB,hTest⟩ := htest
  have hb : BddAbove (Set.range (K ω A)) := by
    refine ⟨(1:ℝ)⁻¹^2,?_⟩
    rintro _ ⟨q,rfl⟩
    exact h.kernel_le q
  let ξ := ClassTest.cross β A - 1 - ClassTest.slack β r
  have hξ : 0 < ξ := by unfold ξ; linarith
  let c := crossFactor A/4
  have hc : 0 < c := div_pos (crossFactor_pos A) (by norm_num)
  have hLim := tendsto_rpow_atTop hξ
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hLim.eventually_gt_atTop (B/c))
  obtain ⟨N,hN⟩ := exists_nat_gt R
  obtain ⟨n,hn,hQ,hTail⟩ := hJ (N+1)
  let p := Fixed.P hw n
  have hp : 0 < p := Fixed.Ppos hw n
  have hpR : R ≤ p := by
    have hDen := CF.den_gt hw N
    have h₁ : (N:ℝ) ≤ Fixed.P hw (N+1) := Nat.cast_le.mpr hDen.le
    exact hN.le.trans (h₁.trans (Fixed.P_mono hw hn))
  have hstar : Fixed.star hw A n ≤ 4*(Fixed.Q hw n)^(2-A) := by
    apply Fixed.star_le hw
    intro j hj
    exact hTail j hj
  have hLx := cross_lower hw hA hb n hQ hstar
  have hLt := budget_lower (r := r) hw n hQ
  have hProd := mul_le_mul hLx hLt
    (by positivity : 0 ≤ (1/4:ℝ)*p^(1-ClassTest.slack β r))
    (Fixed.cross_pos hw hb n).le
  have hE : c*p^ξ*p^2 ≤ Fixed.cross hw A n * Fixed.T hw r n := by
    refine le_trans (le_of_eq ?_) hProd
    have he : (p:ℝ)^ξ*p^2 = p^(ClassTest.cross β A+(1-ClassTest.slack β r)) := by
      rw [← Real.rpow_two,← Real.rpow_add hp]
      congr 1
      unfold ξ
      ring
    change crossFactor A/4*p^ξ*p^2 = _
    rw [mul_assoc (crossFactor A/4),he,Real.rpow_add hp]
    ring
  have hsmall : c*p^ξ ≤ B := by
    exact le_of_mul_le_mul_right ((hE.trans (hTest n))) (sq_pos_of_pos hp)
  have hbig : B < c*p^ξ := by
    have he := (div_lt_iff₀ hc).1 (hR p hpR)
    exact he.trans_eq (mul_comm _ _)
  exact (not_lt_of_ge hsmall) hbig

end KAM.II.Jump



