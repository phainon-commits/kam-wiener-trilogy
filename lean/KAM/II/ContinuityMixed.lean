import KAM.I.GridBuild

/-! Reading the mixed jet on one specific output, and comparing it with real samples. -/
noncomputable section
namespace KAM.II
open KAM.I Strip
open Wiener (L1 X)
open Fit (diskCoeff disk_zero disk_bound pairCoeff Bidisk extract_error)
variable {ω τ γ C r s A B : ℝ} {a b : X} {p : ℕ}

theorem mixed_row (h : Shell.Box ω τ γ C r (p+1:ℕ) 1 A a b)
    (ha : Shell.LowCosine r a) (hb : Shell.HighCosine r p (p+1) b) (hp : 1 < p)
    (hω : Irrational ω) (hs : 0 ≤ s)
    (hd : Bidisk (h.difference s) (Metric.ball 0 2) B) :
    Jet.gridConstant ω A 1 * Strip.K ω (r-s) (p+1) ≤
      ‖pairCoeff (h.difference s) 1 0 (↑(p+1:ℕ):ℤ)‖ := by
  have hu := h.pos
  have hv := mul_pos hu h.npos
  have hq : 0 < p+1 := by omega
  have h1 : (1:ℤ) ∈ Wiener.indices p := by simp;omega
  have h2 : (p:ℤ) ∈ Wiener.indices p := by simp
  obtain ⟨d,hdv,_,hdt⟩ := Jet.formal_front ω (p := p) (by omega) h1 h2
    (show 0 ≤ 1/(2*(A*↑(p+1:ℕ))) by positivity)
    (show 0 ≤ (↑(p+1:ℕ):ℝ)^(-r)/(2*(A*1)) by positivity) (Nat.lt_succ_self 1)
  have hval := Jet.pair_identity (v:=A*1) (f := Jet.highForce p (p+1) r A (A*1)) hd hω hs
    (h.slice_cosine ha hb hp hω hs (η := 0) le_rfl zero_le_one)
    (Jet.pair_supported (by omega : 0 < p) _ _) (by
      intro η hη hη'
      refine ⟨_,h.slice_cosine ha hb hp hω hs hη.le hη',?_⟩
      intro x _ _
      simp [Shell.Box.difference,Shell.Box.slice]) (m := 1) hdv (↑(p+1:ℕ))
  rw [show ((1:ℕ):ℤ)+1+(p-1)=↑(p+1:ℕ) by omega] at hdt
  have hg₁ := Jet.gap_nonneg ω 1
  have hg₂ := Jet.gap_nonneg ω ((p:ℤ)+((1:ℕ):ℤ))
  have e := hdt.amplitude (by positivity)
  have hh : (↑(p+1:ℕ):ℝ)^s * ‖Jet.read s (pairCoeff (h.difference s) 1 0) (↑(p+1:ℕ))‖ =
      ‖pairCoeff (h.difference s) 1 0 (↑(p+1:ℕ):ℤ)‖ := by
    rw [← Wiener.weight_of_nat hq,Jet.read,Wiener.mul_norm_coeff (Wiener.weight_pos s)]
  rw [hval,norm_smul,Real.norm_of_nonneg hv.le] at hh
  have hn := Jet.normalized_star ω r s hu hv (m := 1) (p := p) hq (by omega)
  rw [Nat.factorial_one,Nat.cast_one,one_mul] at hn
  apply hn.trans
  apply le_trans _ hh.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hv.le
  simpa only [Nat.cast_add,Int.cast_natCast,Nat.factorial_one,Nat.cast_one] using e

theorem row_dist (u v : L1) (i : ℤ) : ‖u i‖ ≤ dist u v + ‖v i‖ := by
  rw [dist_eq_norm]
  have he := norm_sub_norm_le (u i) (v i)
  exact sub_le_iff_le_add.mp (he.trans (Wiener.norm_apply_le (u-v) i))

theorem first_error {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {f : ℂ → Y} (hd : DiffContOnCl ℂ f (Metric.ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    dist (diskCoeff f 1) (x⁻¹ • (f x - f 0)) ≤ x*(2*B) := by
  simpa only [Fit.extract,pow_one,Grid.row,Finset.range_one,Finset.sum_singleton,pow_zero,
    one_smul,disk_zero hd] using extract_error hd hb 1 hx hx'

theorem row_smul (v : L1) (x : ℝ) (i : ℤ) : ‖(x • v) i‖ = ‖x‖ * ‖v i‖ := by
  change ‖x • (v i : ℂ)‖ = _
  exact norm_smul x (v i : ℂ)

theorem mixed_bound {g : ℂ → ℂ → L1} {S : Set ℂ} (h : Bidisk g S B)
    {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (hy : 0 < y) (hy' : y ≤ 1/2) (i : ℤ) :
    ‖pairCoeff g 1 0 i‖ ≤ y*(2*B) + y⁻¹ * (x*(2*B) + x⁻¹ * ‖(g y x - g y 0) i‖) := by
  have h0 : diskCoeff (g 0) 1 = 0 :=
    norm_le_zero_iff.mp (disk_bound (f := g 0) (B := 0) (by simp [h.zero]) 1)
  have hg := h.cover (show (y:ℂ) ∈ Metric.closedBall (0:ℂ) 1 by
    simpa [Metric.mem_closedBall,abs_of_pos hy] using (show y ≤ 1 by linarith))
  have ho := first_error (h.hol_x 1) (h.bound_x 1) hy hy'
  have hi := first_error (h.inner _ hg) (h.bound _ hg) hx hx'
  rw [h0,sub_zero] at ho
  have ho' := (row_dist _ _ i).trans (add_le_add ho le_rfl)
  have hi' := (row_dist _ _ i).trans (add_le_add hi le_rfl)
  erw [row_smul,Real.norm_of_nonneg (inv_pos.mpr hy).le] at ho'
  erw [row_smul,Real.norm_of_nonneg (inv_pos.mpr hx).le] at hi'
  exact ho'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi' (by positivity)))

end KAM.II
