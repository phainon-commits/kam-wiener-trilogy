import KAM.III.SharpHigh
import KAM.III.SharpDamp

/-! Resolving the full off-band tail with two derivatives and one spare strip. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def spare := Real.sqrt ceiling * Real.sqrt (8*Bands.D 2)

theorem spare_pos : 0 < spare := by
  have := ceiling_pos
  have := Bands.D_pos 2
  unfold spare
  positivity

theorem outer_power {m : ℝ} (hp : 0 < P) (hm : 0 ≤ m) (hl : P ≤ L) :
    8*(Bands.D 2*(L:ℝ)^(0.99:ℝ))/(widthCost P m^2*L) ≤
      (Real.sqrt (8*Bands.D 2)*(P:ℝ)^(-0.0045:ℝ))^2 := by
  have hp' : (0:ℝ) < P := by positivity
  have hl' := hp'.trans_le (Nat.cast_le.mpr hl)
  have hc := Bands.D_pos 2
  have hδ := width_pos hp hm
  rw [div_le_iff₀ (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  have hδ' := pow_le_pow_left₀ (by positivity) (width_ge (P:=P) hm) 2
  refine le_trans (b := 8*Bands.D 2*((P:ℝ)^(-0.0045:ℝ))^2*
    (((P:ℝ)^(-0.0005:ℝ))^2*L)) ?_ (by gcongr)
  rw [mul_assoc (8*Bands.D 2),← mul_assoc _ _ (L:ℝ),← mul_pow,← Real.rpow_add hp',
    ← Real.rpow_two,← Real.rpow_mul hp'.le,← mul_assoc]
  have hn := Real.rpow_le_rpow_of_nonpos hp' (Nat.cast_le.mpr hl)
    (by norm_num : (-0.01:ℝ) ≤ 0)
  have he : (L:ℝ)^(0.99:ℝ) ≤ (P:ℝ)^(-0.01:ℝ)*L :=
    (show (L:ℝ)^(0.99:ℝ) = (L:ℝ)^(-0.01:ℝ)*L by
      rw [← Real.rpow_add_one hl'.ne'];norm_num).le.trans (mul_le_mul_of_nonneg_right hn hl'.le)
  rw [show ((-0.0045:ℝ)+ -0.0005)*2 = -0.01 by norm_num]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8*Bands.D 2)).trans_eq (by ring)

theorem outer_mass (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hp : 0 < P) (hP : P ≤ N+1) (hN : N < L)
    (i : ℤ) (hi : widthCost P ‖proj N f‖*L ≤ |(i:ℝ)-L|) :
    mass (2*tiny L) (carrier (L:ℤ) (axis ω r 0 f)) i ≤ spare*(P:ℝ)^(-0.0045:ℝ) := by
  have hl := Nat.zero_lt_of_lt hN
  have hρ : 0 < (1/32:ℝ)/L := by positivity
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have ha := narrow_slope h reg hf ht he hp hP hN
  have hb := wide_rough h reg hf he (by decide : 2 ≤ 4) (by norm_num : (0:ℝ) ≤ 0.99) (by norm_num)
  obtain ⟨hc,hc'⟩ := hb.1.restrict (by unfold wide; positivity : 0 ≤ wide L)
  have hδ := width_pos hp (norm_nonneg (proj N f))
  have hd := Bands.D_pos 2
  have he' := (hc'.trans hb.2).trans (mul_le_of_le_one_right (by positivity) ht)
  have hv := outside_row hl hδ hρ hu.mem hu.deriv (Jet.unpack_real _ _).2 ha hc he' i hi
  rw [spare,mul_assoc]
  exact geometric_mass (actual_wave h reg hf he hl i) (by positivity)
    (hv.trans (outer_power hp (norm_nonneg _) (hP.trans hN)))

end KAM.III.Sharp
