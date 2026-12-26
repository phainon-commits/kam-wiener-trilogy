import KAM.I.FitPhi

/-! The analytic increment divided by the radius is expanded on a normalized
disk. Only convergence along the real radius and coefficient bounds are used. -/
open Filter Topology
namespace KAM.I.Fit
open Strip Envelope Grid
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {ω A t c C a : ℝ} {q m : ℕ}

theorem row_remainder {f : ℕ → Y} {u B : ℝ} {y : Y}
    (hu : |u| ≤ 1/2) (hf : ∀ i, ‖f i‖ ≤ B)
    (hs : Tendsto (fun n => t • row n f u) atTop (𝓝 y)) (m : ℕ) :
    ‖y - t • row m f u‖ ≤ |t| * (|u|^m * (2*B)) := by
  have h : Tendsto (fun n => m+n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => Nat.le_add_left n m) tendsto_id
  apply le_of_tendsto' (((hs.comp h).sub tendsto_const_nhds).norm)
  intro n
  change ‖t • row (m+n) f u - t • row m f u‖ ≤ _
  rw [row_split, smul_add, add_sub_cancel_left, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (row_norm hu (fun i => hf (m+i)) n) (by positivity)) (abs_nonneg _)

theorem low_estimate (hb : BddAbove (Set.range (K ω A))) (ht : 0 < t)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hq : 0 < q) (hl : t*q ≤ c) {f : ℕ → Y} {y z : Y}
    (hf : ∀ i, ‖f i‖ ≤ C*a*phi ω A q)
    (hs : Tendsto (fun n => t • row n f (t*q/(2*c))) atTop (𝓝 y))
    (hz : z = t • row m f (t*q/(2*c))) :
    ‖y-z‖ ≤ (2*C/c^m)*(t*M m (K ω A) t)*a := by
  have h0 : 0 ≤ t*q/(2*c) := by positivity
  have hu : |t*q/(2*c)| ≤ 1/2 := by
    rw [abs_of_nonneg h0,div_le_iff₀ (by positivity)]
    linarith
  have hq' : (q:ℝ) ≤ 1/t := (le_div_iff₀' ht).mpr (hl.trans hc')
  have h := phi_M hb ht hq m
  rw [min_eq_left hq',cut,min_eq_right (hl.trans hc')] at h
  rw [hz]
  apply (row_remainder hu hf hs m).trans
  rw [abs_of_pos ht,abs_of_nonneg h0]
  have hb' := (norm_nonneg _).trans (hf 0)
  calc
    _ ≤ t * ((t*q/c)^m * (2*(C*a*phi ω A q))) := by
      have hv : t*q/(2*c) ≤ t*q/c :=
        div_le_div_of_nonneg_left (by positivity) hc (by linarith)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h0 hv m) (by positivity)) ht.le
    _ = (2*C/c^m)*(t*(phi ω A q*(t*q)^m))*a := by rw [div_pow]; ring
    _ ≤ _ := by gcongr

omit [NormedSpace ℝ Y] in
theorem high_estimate (hb : BddAbove (Set.range (K ω A))) (ht : 0 < t)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hq : 0 < q) (hl : c < t*q) {y : Y}
    (hy : ‖y‖ ≤ t*(C*a*phi ω A (min (q:ℝ) (1/t)))) (m : ℕ) :
    ‖y‖ ≤ (2*C/c^m)*(t*M m (K ω A) t)*a := by
  let p := phi ω A (min (q:ℝ) (1/t))
  have hp : 0 ≤ p := by
    exact (K_nonneg ω A q).trans (le_phi hb (min_le_left _ _))
  have h : p*c^m ≤ M m (K ω A) t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (le_min hc' hl.le) m) hp).trans
      (phi_M hb ht hq m)
  apply hy.trans
  calc
    _ ≤ 2*(t*(C*a*p)) := by change t*(C*a*p) ≤ _; linarith [show 0 ≤ t*(C*a*p) by positivity]
    _ = (2*C/c^m)*(t*(p*c^m))*a := by field_simp
    _ ≤ _ := by gcongr

end KAM.I.Fit
