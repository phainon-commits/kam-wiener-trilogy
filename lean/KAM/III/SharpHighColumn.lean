import KAM.III.SharpRetain

/-! Reduction to the retained band, with the correct scale after normalizing a real pair. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem high_column (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hQ : h.Q j ≤ 8*L)
    {G : ℝ} (hg : Retain ω L (carrier (L:ℤ) (axis ω r 0 f))
      (widthCost (h.P j) ‖proj N f‖) G) (z : ℂ) (hz : ‖z‖ = 1) :
    4*Real.pi^2*‖column ω r 0 f (cosine L z hz)‖ ≤
      G+omitCost*(h.Q j:ℝ)^(2-r)*(‖proj N f‖+error (h.P j)) := by
  let x := ‖proj N f‖+error (h.P j)
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hl := Nat.zero_lt_of_lt hN
  obtain ⟨M,hm,hb,hm'⟩ := high_prefix h hQ
  have hh := retain_sum h reg hf ht he hp hP hN hb hg
  have hu := unpack_bound (test_column h reg hf he hl hm hb (fun _ => zero_le_one)
    (fun _ => rfl) zero_le_one (fun _ => le_rfl) hh z hz)
  have ha : (h.P j:ℝ)^(-0.0045:ℝ) ≤ x := (save hp (by norm_num [c₀])).trans
    (le_add_of_nonneg_left (norm_nonneg _))
  have hd := Bands.D_pos 1
  have he' := (wide_slope h reg hf ht he hp hP hN).2.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ‖proj N f‖) (save hp (by norm_num [c₀]))) hd.le)
  have := flattenCost_pos
  have := spare_pos
  have := decayFactor_pos
  obtain hh' := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha spare_pos.le)
      (by positivity : 0 ≤ M^2*decayFactor))
    (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ flattenCost*M^2)))
    (by positivity : 0 ≤ 4*Real.pi^2*(L:ℝ)^(-r))
  rw [one_mul] at hu
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*Real.pi^2)).trans
  rw [← mul_assoc,add_assoc,mul_add,mul_div_cancel₀ _ (by positivity : 4*Real.pi^2*(L:ℝ)^(-r) ≠ 0)]
  apply add_le_add le_rfl
  refine hh'.trans_eq ?_
  rw [hm',← volume_cancel (Q:=h.Q j) hl]
  unfold omitCost x
  ring

end KAM.III.Sharp
