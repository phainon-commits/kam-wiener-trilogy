import KAM.Supplement.WideTail
import KAM.Supplement.DelayedConvergents
import KAM.III.SharpRange

/-! A sixth-power auxiliary window. Only the arithmetic damping estimate uses this exponent. -/
noncomputable section
namespace KAM.III.ReadyPairs

open KAM.I KAM.I.Strip
variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

private theorem sixth_of_successor {i : ℕ} {c e : ℝ} (_hc : 0 ≤ c)
    (hs : (CF.den hw (i+1):ℝ) ≤ c*(CF.den hw i:ℝ)^e) :
    (CF.pair hw i).W (6:ℝ) ≤ c^2*(CF.den hw i:ℝ)^(2*e-(6:ℝ)) := by
  let q : ℝ := CF.den hw i
  have hq : 0 < q := Nat.cast_pos.mpr (den_pos hw _)
  change q^(-(6:ℝ))*(CF.den hw (i+1):ℝ)^2 ≤ c^2*q^(2*e-(6:ℝ))
  calc
    _ ≤ q^(-(6:ℝ))*(c*q^e)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)
    _ = _ := by
      rw [mul_pow,← Real.rpow_two (q^e),← Real.rpow_mul hq.le,mul_comm e 2,
        mul_left_comm,← Real.rpow_add hq]
      congr 2
      ring

theorem sixth_sharp {i : ℕ} (hi : h.index 0 ≤ i) :
    (CF.pair hw i).W (6:ℝ) ≤ 4*(CF.den hw i:ℝ)^(4-(6:ℝ)) := by
  simpa only [show (2:ℝ)^2=4 by norm_num,show (2:ℝ)*2=4 by norm_num] using
    sixth_of_successor (by norm_num : (0:ℝ) ≤ 2) (h.successor_sharp i hi)

theorem sixth_ordinary (i : ℕ) (hi : h.index 0 ≤ i)
    (ho : ∀ j, i ≠ h.index j ∧ i ≠ h.index j+1) :
    (CF.pair hw i).W (6:ℝ) ≤ 4*(CF.den hw i:ℝ)^(2-(6:ℝ)) := by
  have he : (CF.den hw (i+1):ℝ) ≤ 2*(CF.den hw i:ℝ)^(1:ℝ) := by
    simpa only [Real.rpow_one] using h.ordinary_successor i hi ho
  simpa only [show (2:ℝ)^2=4 by norm_num,mul_one] using
    sixth_of_successor (by norm_num : (0:ℝ) ≤ 2) he

theorem sixth_tail (j i : ℕ) (hi : h.index j+2 ≤ i) :
    (CF.pair hw i).W (6:ℝ) ≤ 4*(h.Q j:ℝ)^(2-(6:ℝ)) := by
  have hstart := h.index_mono (show 0 ≤ j by omega)
  have hstart' : h.index 0 ≤ i := by omega
  by_cases he : ∃ a, i=h.index a ∨ i=h.index a+1
  · obtain ⟨a,ha⟩ := he
    have hja : j+1 ≤ a := by
      by_contra! ht
      have hm := h.index_mono (show a ≤ j by omega)
      omega
    have hm : (h.U (j+1):ℝ) ≤ CF.den hw i := by
      refine Nat.cast_le.mpr (KAM.II.den_mono hw ?_)
      have hh := h.index_mono hja
      omega
    refine (h.sixth_sharp hstart').trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hq : (0:ℝ) < h.Q j := Nat.cast_pos.mpr (den_pos hw _)
    have he := Real.rpow_le_rpow_of_nonpos (pow_pos hq 2)
      ((h.delayed_Q_squared j).trans hm) (by norm_num : 4-(6:ℝ) ≤ 0)
    rw [← Real.rpow_two,← Real.rpow_mul hq.le,show (2:ℝ)*(4-(6:ℝ))=2-6 by norm_num] at he
    exact he
  · refine (h.sixth_ordinary i hstart'
      (fun a => ⟨fun hh => he ⟨a,Or.inl hh⟩,fun hh => he ⟨a,Or.inr hh⟩⟩)).trans ?_
    have hr := Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr (den_pos hw (h.index j+2))) (Nat.cast_le.mpr (KAM.II.den_mono hw hi))
      (by norm_num : 2-(6:ℝ) ≤ 0)
    exact mul_le_mul_of_nonneg_left hr (by norm_num)

end KAM.III.ReadyPairs

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem sixth_row (h : ReadyPairs hw) (j : ℕ) {i : ℕ} (hi : h.Q j ≤ i) :
    Strip.K ω (6:ℝ) i ≤ 4*(h.Q j:ℝ)^(2-(6:ℝ)) := by
  have hp : 0 < i := lt_of_lt_of_le (ReadyPairs.den_pos hw _) hi
  obtain ⟨l,hl,hl'⟩ := CF.bracket hw hp
  have hn : h.index j+2 ≤ l := by
    by_contra! hb
    exact hl'.not_ge ((den_mono hw (show l+1 ≤ h.index j+2 by omega)).trans hi)
  apply le_trans _ (h.sixth_tail j l hn)
  have hu : 0 < (CF.den hw l:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  change Strip.K ω (6:ℝ) i ≤ (CF.den hw l:ℝ)^(-(6:ℝ)) * (CF.den hw (l+1):ℝ)^2
  rw [Strip.K,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hu (Nat.cast_le.mpr hl) (by norm_num))
    (High.before_den hw hp hl') (sq_nonneg _) (by positivity)

theorem sixth_discount {l q : ℝ} (hl : 0 < l) (hh : 8*l ≤ q) :
    4*q^(2-(6:ℝ)) ≤ l^(-(6:ℝ))*q^2/2 := by
  have hq : 0 < q := by linarith
  have hh' : (8:ℝ) ≤ (8:ℝ)^(6:ℝ) := Real.self_le_rpow_of_one_le (by norm_num) (by norm_num)
  have h₁ := (mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hl.le (6:ℝ))).trans
    ((Real.mul_rpow (by norm_num) hl.le).symm.trans_le (Real.rpow_le_rpow (by positivity) hh
      (by norm_num)))
  rw [Real.rpow_sub hq,Real.rpow_two,Real.rpow_neg hl.le]
  have h₂ := Real.rpow_pos_of_pos hl (6:ℝ)
  have h₃ := Real.rpow_pos_of_pos hq (6:ℝ)
  field_simp
  linarith

theorem chosen_rangeR (h : ReadyPairs hw) (j : ℕ) (hP : h.P j ≤ L) (hQ : 8*L < h.Q j) :
    ∃ w : Window ω (L-1), w.P = h.P j ∧ w.Q = h.Q j ∧ w.InRange (6:ℝ) L := by
  have hl : 0 < L := (show 0 < h.P j from ReadyPairs.den_pos hw _).trans_le hP
  have hl' : 0 < (L:ℝ) := by positivity
  let w : Window ω (L-1) :=
    ⟨CF.pair hw (h.index j+1),show h.P j ≤ 8*(L-1+1) by omega,
      show 8*(L-1+1) < h.Q j by omega,⟨hw,h.index j+1,rfl⟩⟩
  refine ⟨w,rfl,rfl,by omega,hP,hQ,?_⟩
  have hq := w.Qpos
  have hbound : rho ω (6:ℝ) (L-1) ≤ (L:ℝ)^(-(6:ℝ))*(w.Q:ℝ)^2/2 := by
    apply rho_le (by positivity)
    intro i hi
    have hi' : L ≤ i := by omega
    by_cases hb : i < w.Q
    · have hc := chord_pos hw (by exact_mod_cast (hl.trans_le hi').ne' : (i:ℤ) ≠ 0)
      have he : (chord ω i)⁻¹ ≤ (w.Q:ℝ)/2 := by
        rw [inv_le_iff_one_le_mul₀ hc]
        linarith only [w.chord_min (hl.trans_le hi') hb]
      rw [Strip.K,div_eq_mul_inv,← inv_pow]
      refine (mul_le_mul (Real.rpow_le_rpow_of_nonpos hl' (Nat.cast_le.mpr hi')
        (by norm_num : -(6:ℝ) ≤ 0)) (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) he 2)
        (sq_nonneg _) (by positivity)).trans ?_
      linarith only [mul_nonneg (Real.rpow_nonneg hl'.le (-(6:ℝ))) (sq_nonneg (w.Q:ℝ))]
    exact (sixth_row h j (le_of_not_gt hb)).trans (sixth_discount hl'
      (show 8*(L:ℝ) ≤ h.Q j by exact_mod_cast hQ.le))
  refine (mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ (L:ℝ)^(6:ℝ))).trans_lt ?_
  rw [Real.rpow_neg hl'.le]
  have he := Real.rpow_pos_of_pos hl' (6:ℝ)
  field_simp
  norm_num

end KAM.III.Sharp
