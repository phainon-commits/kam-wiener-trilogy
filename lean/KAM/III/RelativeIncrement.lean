import KAM.III.RelativeBand

/-! Taking the Cauchy loss at each actual input frequency instead of
at the final truncation keeps all the mass weights. -/
noncomputable section
namespace KAM.III.Relative
open KAM.I KAM.I.Strip KAM.II KAM.III.High KAM.III.Slow
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} {f : X} {K N L : ℕ} {ξ ζ : Strip.Seq}

def narrow (L : ℕ) := (1/4096:ℝ)/L

theorem jet_on_width {u : Strip.Seq} (hL : 0 < L)
    (hu : Mem (width L) u) {d : ℕ} (hd : d ≤ 7) :
    Mem (narrow L) (jet d u) ∧
      size (narrow L) (jet d u) ≤ (4096*(L:ℝ))^d * size (width L) u := by
  have ht : 0 < narrow L := by unfold narrow; positivity
  have he : (narrow L)⁻¹ = 4096 * (L:ℝ) := by unfold narrow; rw [inv_div]; ring
  let σ := width L
  have h (n : ℕ) : Mem (σ - n*narrow L) (jet n u) ∧
      size (σ - n*narrow L) (jet n u) ≤ (4096*(L:ℝ))^n * size σ u := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul]
      exact ⟨hu,le_rfl⟩
    | succ n ih =>
      obtain ⟨ha,hb⟩ := ih.1.derivative ht
      have hc := hb.trans (mul_le_mul_of_nonneg_left ih.2 (by positivity))
      rw [he] at hc
      rw [Nat.cast_succ,show σ - (n+1:ℝ)*narrow L = σ - n*narrow L - narrow L by ring]
      exact ⟨ha,hc.trans_eq (by ring)⟩
  have hb : narrow L ≤ σ - d*narrow L := by
    rw [show σ = 8 * narrow L by unfold σ narrow width; ring]
    have hd' : (d:ℝ) ≤ 7 := by exact_mod_cast hd
    linarith [mul_le_mul_of_nonneg_right hd' ht.le]
  obtain ⟨ha,hc⟩ := (h d).1.restrict hb
  exact ⟨ha,hc.trans (h d).2⟩

theorem Good.lip (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hK : 0 < K) (hKN : K ≤ N) (hn : N ≤ L)
    (hx : Good ω f K L ξ) (hy : Good ω f K N ζ) :
    size (width L) (ξ-ζ) ≤ 2*size (width L) (band ω r 0 f N L) := by
  have hs := prefix_solution reg hw hf hK
  have hw₁ := width_spare hK (hKN.trans hn)
  obtain ⟨hd,hd'⟩ := hs.deriv.restrict hw₁
  obtain ⟨hy',hb⟩ := hy.mem.restrict (width_anti (hK.trans_le hKN) hn)
  exact hx.eqn.dist hy.eqn (width_pos (hK.trans_le (hKN.trans hn))).le (hs.mem.restrict hw₁).1
    hd (hd'.trans (hs.small.trans (by norm_num))) hx.mem hy' hx.bound (hb.trans hy.bound)

theorem good_base (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hK : 0 < K) :
    Good ω f K K 0 := by
  have hs := prefix_solution reg hw hf hK
  have hp := width_pos hK
  refine ⟨mem_zero _,(size_zero _).le.trans hp.le,?_,?_⟩
  · intro i; simp
  · have hw₁ := (le_add_of_nonneg_right hp.le).trans (width_spare hK le_rfl)
    unfold IsChart
    rw [Newton.compose_zero hp.le (hs.mem.restrict hw₁).1,zero_add]

theorem Good.base_eq (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hK : 0 < K)
    (hx : Good ω f K K ξ) : ξ = 0 := by
  have ht := hx.lip reg hw hf hK le_rfl le_rfl (good_base reg hw hf hK)
  rw [sub_zero,band,sub_self,size_zero,mul_zero] at ht
  exact hx.mem.size_eq_zero ht

theorem Good.change (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hK : 0 < K) (hKN : K ≤ N)
    (hn : ((N+1:ℕ):ℝ) ≤ M (h.P j))
    (hx : Good ω f K (N+1) ξ) (hy : Good ω f K N ζ) :
    Mem (width (N+1)) (ξ-ζ) ∧
    size (width (N+1)) (ξ-ζ) ≤
      2 * (costD 0 * (h.P j:ℝ)^2 * ((N+1:ℕ):ℝ)^(-r) * (‖proj (N+1) f‖ - ‖proj N f‖)) := by
  have hp := width_anti (hK.trans_le hKN) (Nat.le_succ N)
  refine ⟨(hx.mem.sub (hy.mem.restrict hp).1).1,?_⟩
  refine (hx.lip reg hw hf hK hKN (Nat.le_succ _) hy).trans ?_
  obtain ⟨m,hm,hm',he⟩ := high_prefix h j (by positivity) hn
  have hb (i : ℕ) (hi : N < i) (hi' : i ≤ N+1) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m 8 ∧
        m^2 * (i:ℝ)^(((0:ℕ):ℝ)-r) ≤ spacingConstant * (h.P j:ℝ)^2 * ((N+1:ℕ):ℝ)^(-r) := by
    rw [show i=N+1 by omega]
    exact ⟨m,hm,hm',by rw [he,Nat.cast_zero,zero_sub]⟩
  have hv := (band_moment h.data reg (Nat.le_succ N) le_rfl hf
    (by decide : (0:ℕ) ≤ 7) (by norm_num : (0:ℝ) ≤ 8) hb).2
  rw [← mul_assoc (512^0 * cost 8),← mul_assoc (512^0 * cost 8)] at hv
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

end KAM.III.Relative
