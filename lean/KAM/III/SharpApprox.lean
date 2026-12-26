import KAM.III.SharpWave

/-! Approximation by the unperturbed inverse at the true transported phase, for symmetric tests. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem same_inverse (hd : Mem ρ (D u)) (hρ : 0 ≤ ρ) {c : Strip.Seq}
    (hb : Mem ρ b) (hc : Mem ρ c) (he : conv (jacobi ω u) b = unit)
    (hf : conv (jacobi ω u) c = unit) : b = c := by
  have hs := mem_slope hd
  have hm : Mem ρ (jacobi ω u) := (hs.product (hs.translate_bound ω).1 hρ).1
  have h := conv_assoc (weight_pos ρ) (weight_add hρ) hb.summable hm.summable hc.summable
  rw [conv_comm b (jacobi ω u),he,hf,conv_comm b unit,show conv unit c = c from unit_conv _,
    show conv unit b = b from unit_conv _] at h
  exact h.symm

def flattenCost : ℝ := 1960*(prefixSingleFactor r (1/512))^2*Real.exp (4*Real.pi)

theorem flattenCost_pos : 0 < flattenCost := by
  have hp := prefixSingleFactor_pos (by norm_num [r] : 0 ≤ r) (by norm_num : (0:ℝ) < 1/512)
  unfold flattenCost
  positivity

theorem test_column (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hl : 0 < L)
    (hm : 0 < M) (hp : PrefixMajorant ω L M r)
    {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a (-i) = a i)
    (hA : 0 ≤ A) (hb : ∀ i, a i ≤ A) {G : ℝ}
    (hg : Bound a (flat ω (carrier (L:ℤ) (axis ω r 0 f))) G) (z : ℂ) (hz : ‖z‖ = 1) :
    let u := axis ω r 0 f
    Bound a (Jet.unpack 0 (column ω r 0 f (cosine L z hz)))
      ((L:ℝ)^(-r)*(G+A*(flattenCost*M^2*size (wide L) (D u)))) := by
  let u := axis ω r 0 f
  have hl' : 1 ≤ (L:ℝ) := Nat.one_le_cast.mpr hl
  have hl₀ := zero_lt_one.trans_le hl'
  have hρ : 0 < wide L := by unfold wide; positivity
  have hw₀ : wide L ≤ (1/64:ℝ)/L := div_le_div_of_nonneg_right (by norm_num) hl₀.le
  have hu := shrink_solution (finite_prefix reg hw h.data.out hl hf he).1
    (show (1/64:ℝ)/L ≤ (1/32:ℝ)/L from div_le_div_of_nonneg_right (by norm_num) hl₀.le)
  obtain ⟨b,hb₀,_,hbe,hbn,_⟩ := slope_reciprocal_small ω (hρ.le.trans hw₀) hu.deriv hu.small
  have hv := shrink_solution hu hw₀
  obtain ⟨c,hc,hc',hce,hcn,hcd⟩ := slope_reciprocal_small ω hρ.le hv.deriv hv.small
  have heq := same_inverse hv.deriv hρ.le (hb₀.restrict hw₀).1 hc hbe hce
  subst c
  have hp₀ := polar_actual h.data reg hl hf he hb₀ hbe hbn
  let σ := (1/512:ℝ)/L
  have hσ : 0 < σ := by unfold σ; positivity
  have hh : 2*σ < wide L := by
    unfold σ wide
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num) hl₀
  have hw₁ : wide L ≤ 1 := (div_le_iff₀ hl₀).mpr (by linarith)
  have hi : SingleCost ω σ (prefixSingleFactor r (1/512)*M) := hp.singleCost hw hl' hm (by norm_num [r]) (by norm_num : (0:ℝ) < 1/512)
  have ht := flat_error reg hσ hh hw₁ hi (mem_carrier hv.mem hρ.le (L:ℤ))
    (carrier_sup hv (Jet.unpack_real _ _).2 hl (wide_height L)) hv.deriv hv.small hc hc' hcn hcd
  have hx := from_strip (by linarith : 0 ≤ wide L-σ-σ) ht.1 ht.2 hA hb
  have hy := hx.plus hg ha
  rw [sub_add_cancel] at hy
  exact (polar_bound ha ha' hp₀ hy z hz).mono (by unfold flattenCost; exact le_of_eq (by ring))

end KAM.III.Sharp
