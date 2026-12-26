import KAM.II.EffectivePowers

/-! Exact finite evaluation of the linear baseline in the open regularity range. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip

variable {ω τ γ r s t : ℝ} {N : ℕ}

def scan (ω A : ℝ) (N L : ℕ) :=
  (Finset.range (L+1)).sup' (by simp) (fun q => if N < q then K ω A q else 0)

theorem scan_le (a : Assumptions ω τ γ r s) (N L : ℕ) :
    scan ω (r-s) N L ≤ rho ω (r-s) N := by
  apply Finset.sup'_le
  intro q _
  split
  · exact a.le_rho ‹_›
  · exact (a.rho_pos N).le

theorem le_scan {q L : ℕ} (ω A : ℝ) (hq : N < q) (hl : q ≤ L) :
    K ω A q ≤ scan ω A N L := by
  apply le_trans _ (Finset.le_sup' (f := fun k => if N < k then K ω A k else 0)
    (s:=Finset.range (L+1)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  exact le_of_eq (if_pos hq).symm

def scanExponent (τ A : ℝ) := ⌈(A+1)/(A-2*τ)⌉₊ + 1

theorem scan_tail (a : Assumptions ω τ γ r s) (ha : 2*τ < r-s)
    {W q : ℕ} (hw : 1 ≤ (W:ℝ)) (hg : 4*(γ⁻¹)^2 ≤ W)
    (hn : N+1 ≤ W) (hq : W^scanExponent τ (r-s) ≤ q) :
    K ω (r-s) q ≤ K ω (r-s) (N+1) := by
  let A := r-s
  let n := scanExponent τ A
  have hp : 0 < (W:ℝ) := zero_lt_one.trans_le hw
  have hq' : (W:ℝ)^n ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q:ℝ) := (by positivity : 0 < (W:ℝ)^n).trans_le hq'
  have hA : 0 < A-2*τ := sub_pos.mpr ha
  have he : A+1 ≤ (n:ℝ)*(A-2*τ) := by
    rw [← div_le_iff₀ hA]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hpow : (q:ℝ)^(-(A-2*τ)) ≤ (W:ℝ)^(-A)*(W:ℝ)⁻¹ := by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) hq' (neg_nonpos.mpr hA.le)).trans
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,← Real.rpow_neg_one,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hw (by linarith)
  have hmult : K ω A q = K ω (2*τ) q * (q:ℝ)^(-(A-2*τ)) := by
    rw [K,K,div_mul_eq_mul_div,← Real.rpow_add hq₀,show -(2*τ)+ -(A-2*τ) = -A by ring]
  have hsmall : (γ⁻¹)^2 * (W:ℝ)⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp];linarith
  have hhh : (↑(N+1:ℕ):ℝ)^(-A) ≤ 4*K ω A (N+1) := by
    have hi : 0 < chord ω (↑(N+1:ℕ):ℤ) := chord_pos a.irr (by omega)
    have hh : chord ω (↑(N+1:ℕ):ℤ) ≤ 2 := by
      rw [chord_eq];linarith [Real.sin_le_one (Real.pi * err ω (↑(N+1:ℕ):ℤ))]
    rw [K,← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [hmult]
  calc
    _ ≤ (γ⁻¹)^2 * ((W:ℝ)^(-A)*(W:ℝ)⁻¹) :=
      mul_le_mul (a.divisor.K_bound a.pos q) hpow (by positivity) (sq_nonneg _)
    _ = (W:ℝ)^(-A) * ((γ⁻¹)^2 * (W:ℝ)⁻¹) := by ring
    _ ≤ (↑(N+1:ℕ):ℝ)^(-A) * (1/4) := mul_le_mul
      (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hn)
        (by unfold A;linarith [a.weight])) hsmall (by positivity) (by positivity)
    _ ≤ _ := by change _ ≤ K ω A _;linarith

theorem scan_exact (a : Assumptions ω τ γ r s) (ha : 2*τ < r-s)
    (w : Window ω N) (ht : 0 < t) (ht' : t ≤ 1) (hs : 4*(γ⁻¹)^2*t ≤ 1) :
    scan ω (r-s) N ((w.W t)^scanExponent τ (r-s)) = rho ω (r-s) N := by
  have hn := w.W_N ht ht'
  have hw : 1 ≤ w.W t := by omega
  have hg : 4*(γ⁻¹)^2 ≤ (w.W t:ℝ) :=
    (mul_le_mul_iff_left₀ ht).mp (hs.trans ((first_ge N).trans (w.Q_ge.trans (w.W_mul ht))))
  have hh : w.W t ≤ (w.W t)^scanExponent τ (r-s) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hw
      (show 1 ≤ scanExponent τ (r-s) from Nat.succ_pos _)
  have h₀ := le_scan ω (r-s) (Nat.lt_succ_self N) (hn.trans hh)
  apply le_antisymm (scan_le a _ _) (ciSup_le ?_)
  intro q
  split
  · rename_i hq
    have hi : N < q := by exact_mod_cast hq
    rcases le_total q ((w.W t)^scanExponent τ (r-s)) with hq'|hq'
    · exact le_scan _ _ hi hq'
    · exact (scan_tail a ha (Nat.one_le_cast.mpr hw) hg hn hq').trans h₀
  · exact (K_nonneg _ _ _).trans h₀

end KAM.II.Effective
