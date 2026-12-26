import KAM.I.GridActual
import KAM.I.JetExtract

/-! A mixed derivative test using two real cosines. Unlike the scaled
disk test, the amplitudes live in a fixed real unit ball. -/
noncomputable section
namespace KAM.I.Jet
open Strip Grid
open Wiener (X proj indices)

variable {ω r s : ℝ} {p q n : ℕ} {Q : X → X}

theorem test_amplitude (ω r s : ℝ) (hq : 0 < q) (h : q ≤ 2*p) (n : ℕ) :
    gridConstant ω 2 n * Envelope.H n (K ω (r-s)) q ≤
      (n.factorial:ℝ) * ((q:ℝ)^s * (2 * ((2*Real.pi)^n *
        (gap ω q * (((q:ℝ)^(-r)/4) * (((p:ℝ)*(gap ω 1*(1/4)))^n / n.factorial)))))) := by
  have hq' : 0 < (q:ℝ) := by positivity
  have he := normalized_star (m := n) ω r s (show 0 < 2/(q:ℝ) by positivity)
    (show (0:ℝ) < 2 by norm_num) hq h
  have hh : gridConstant ω (2/(q:ℝ)) n = gridConstant ω 2 n * (q:ℝ)^n := by
    unfold gridConstant
    rw [mul_assoc (1/2:ℝ) _ ((q:ℝ)^n),← mul_pow]
    congr 2
    field_simp
  rw [hh,div_mul_cancel₀ _ hq'.ne',show (2:ℝ)*2 = 4 by norm_num,mul_assoc] at he
  exact he

theorem test_line (hr : 0 ≤ r) (hp : 1 < p) (hpq : p ≤ q) :
    ∃ a b : X, (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖t • a + b‖ ≤ 1) ∧
      ∀ t : ℝ, unpack r (t • a+b) = pair p (1/4) ((q:ℝ)^(-r)/4) t := by
  obtain ⟨a,ha,ha'⟩ := cosine hr (p := p) (by omega) hpq
  obtain ⟨b,hb,hb'⟩ := cosine hr (p := 1) (q := 1) one_pos le_rfl
  refine ⟨(1/2:ℝ) • a,(1/2:ℝ) • b,?_,?_⟩
  · intro t ht ht'
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ht,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith [norm_nonneg a]
  intro t
  funext i
  simp only [map_add,map_smul,Pi.smul_apply,Pi.add_apply,Complex.real_smul,ha',hb',
    Nat.cast_one,Real.one_rpow,pair]
  by_cases hi : i = 1 ∨ i = -1
  · rw [if_neg (show ¬(i = (p:ℤ) ∨ i = -(p:ℤ)) by omega),if_pos hi,if_pos hi]
    push_cast
    ring
  · rw [if_neg hi,if_neg hi]
    split <;> push_cast <;> ring

theorem test_derivative (hQ : Extends ω r s (n+1) Q) (hp : 1 < p)
    (he : q = p+n) (hn : n ≤ p) {a b : X}
    (hf : ∀ t : ℝ, unpack r (t • a+b) = pair p (1/4) ((q:ℝ)^(-r)/4) t) :
    unpack s (Q b) q = 0 ∧
    ∃ v : ℂ, HasDerivAt (fun t : ℝ => unpack s (Q (t • a+b)) q) v 0 ∧
      gridConstant ω 2 n * Envelope.H n (K ω (r-s)) q ≤
        (n.factorial:ℝ) * ((q:ℝ)^s * (2 * ‖v‖)) := by
  have hq : 0 < q := by omega
  have h1 : (1:ℤ) ∈ indices p := by simp; omega
  have h2 : (p:ℤ) ∈ indices p := by simp
  have hgap := gap_nonneg ω 1
  have hgap' := gap_nonneg ω ((p:ℤ)+n)
  obtain ⟨d,hd,hl,hh⟩ := formal_front ω (p := p) (by omega) h1 h2
    (show (0:ℝ) ≤ 1/4 by norm_num) (show 0 ≤ (q:ℝ)^(-r)/4 by positivity)
    (Nat.lt_succ_self n)
  have ht (t : ℝ) : Supported (indices p) (unpack r (t • a+b)) := by
    rw [hf]
    exact pair_supported (by omega) _ _ _
  have hval (t : ℝ) : unpack s (Q (t • a+b)) =
      formal ω (indices p) (pair p (1/4) ((q:ℝ)^(-r)/4) t) (n+1) (n+1) := by
    rw [hQ p _ (ht t),hf]
  constructor
  · have hz := hval 0
    rw [zero_smul,zero_add] at hz
    rw [hz]
    exact hl.1 _ (by omega)
  refine ⟨d q,?_,?_⟩
  · simp_rw [hval]
    exact hd.deriv _
  rw [show (n:ℤ)+1+(p-1)=(q:ℤ) by omega] at hh
  have hlow := hh.amplitude (by positivity)
  rw [show (p:ℤ)+n=(q:ℤ) by omega,Int.cast_natCast] at hlow
  exact (test_amplitude ω r s hq (by omega : q ≤ 2*p) n).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlow (by norm_num)) (by positivity)) (by positivity))

end KAM.I.Jet
