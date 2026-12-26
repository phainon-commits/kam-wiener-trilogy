import KAM.I.JetLowerStar

/-! One real input tests the full coefficient and both truncation errors. -/
noncomputable section
namespace KAM.I.Jet
open Strip Grid
open Wiener (X proj indices)

variable {ω r s : ℝ} {p q n : ℕ} {Q : X → X}

def starScale (ω : ℝ) (n : ℕ) :=
  gridConstant ω 2 n / (4 * (n.factorial:ℝ) * extractCost (n+1))

theorem starScale_pos (hw : Irrational ω) (n : ℕ) : 0 < starScale ω n :=
  div_pos (gridConstant_pos hw two_pos _) (mul_pos (by positivity) (extractCost_pos _))

theorem Extends.zero_value (hQ : Extends ω r s (n+1) Q) : Q 0 = 0 := by
  apply unpack_inj s
  rw [hQ 0 _ (by simp [Supported]),map_zero,map_zero,formal,iterate_zero_input]

theorem line_cut {a b : X} (hp : 1 < p) (N : ℕ) (hN : N < p)
    (hf : ∀ t : ℝ, unpack r (t • a+b) = pair p (1/4) ((q:ℝ)^(-r)/4) t) (t : ℝ) :
    proj N (t • a+b) = if N = 0 then 0 else b := by
  have he (x : X) (k : ℤ) :
      unpack r (proj N x) k = if k.natAbs ≤ N then unpack r x k else 0 :=
    Wiener.coeff_proj _ _ _ _
  apply unpack_inj r
  funext i
  have hz := hf 0
  rw [zero_smul,zero_add] at hz
  rw [he,hf]
  by_cases hn : N = 0
  · rw [if_pos hn,map_zero]
    by_cases hi : i.natAbs ≤ N
    · rw [if_pos hi,pair,if_neg (by omega),if_neg (by omega)]; rfl
    · rw [if_neg hi]; rfl
  rw [if_neg hn,hz]
  by_cases hi : i.natAbs ≤ N
  · rw [if_pos hi]
    simp [pair,show ¬(i = (p:ℤ) ∨ i = -(p:ℤ)) by omega]
  · rw [if_neg hi,pair,if_neg (by omega)]
    simp

theorem Extends.witness (hQ : Extends ω r s (n+1) Q)
    (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : 1 < p) (he : q = p+n) (hn : n ≤ p) :
    ∃ f : X, ‖f‖ ≤ 1 ∧
      starScale ω n * Envelope.H n (K ω (r-s)) q ≤ (q:ℝ)^s * ‖unpack s (Q f) q‖ ∧
      ∀ N : ℕ, N < p → unpack s (Q (proj N f)) q = 0 := by
  have hq : 0 < q := by omega
  obtain ⟨a,b,hb,hf⟩ := test_line hr hp (show p ≤ q by omega)
  obtain ⟨hz,v,hd,hamp⟩ := test_derivative hQ hp he hn hf
  have ht (t : ℝ) : Supported (indices p) (unpack r (t • a + b)) := by
    rw [hf]
    exact pair_supported (by omega) _ _ _
  let U := Envelope.H n (K ω (r-s)) q
  have hu : 0 < U := mul_pos (by positivity) (K_pos hw _ hq)
  have hx : 0 < (q:ℝ)^s := by positivity
  have hwit : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      starScale ω n * U ≤ (q:ℝ)^s * ‖unpack s (Q (t • a + b)) q‖ := by
    by_contra! hbad
    have heval (t : ℝ) (h₁ : 0 ≤ t) (h₂ : t ≤ 1) :
        ‖unpack s (Q (t • a + b)) q‖ ≤ starScale ω n * U / (q:ℝ)^s :=
      (le_div_iff₀' hx).mpr (hbad t h₁ h₂).le
    have hh := hQ.coeff_test hs a b q ht hd heval
    have hf' := Nat.factorial_pos n
    have hc := extractCost_pos (n+1)
    have hsmall : gridConstant ω 2 n * U ≤ gridConstant ω 2 n * U / 2 := by
      refine hamp.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hh (by norm_num)) hx.le) (by positivity)).trans_eq ?_)
      unfold starScale
      field_simp
      ring
    linarith [mul_pos (gridConstant_pos hw two_pos n) hu]
  obtain ⟨t,h₁,h₂,he'⟩ := hwit
  refine ⟨t • a+b,hb t h₁ h₂,he',fun N hN => ?_⟩
  rw [line_cut hp N hN hf t]
  split
  · rw [hQ.zero_value,map_zero]; rfl
  · exact hz

end KAM.I.Jet
