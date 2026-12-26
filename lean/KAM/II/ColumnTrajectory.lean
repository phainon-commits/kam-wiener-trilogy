import KAM.II.ColumnPath

/-! A real increment and a partial sum of increments on the last
strip, using exact masses and contractivity of prefix projections. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {N : ℕ} {g : X} {z : ℂ}

namespace Window
variable (w : Window ω N)

variable {t y : ℝ}

theorem segment (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : 0 < L) (hp : proj L f = f) (hz : ‖z‖ = 1)
    (hy : ‖f‖ + |y| ≤ Shell.small τ C r) :
    let v := axis ω r s (f + y • cosine L z hz) - axis ω r s f
    Mem ((1/64:ℝ)/L) v ∧ size ((1/64:ℝ)/L) v ≤
      stripFactor r s γ * (L:ℝ)^(-r) * w.budget τ (r-s) L * |y| := by
  let H := cosine L z hz
  have hH : proj L H = H := cosine_proj hL z hz
  have hn (b : ℝ) (hb : b ∈ Set.Icc (-|y|) |y|) :
      ‖f + b • H‖ ≤ Shell.small τ C r := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,show ‖H‖ = 1 from cosine_norm hL z hz,mul_one]
    exact (add_le_add_right (abs_le.mpr hb) _).trans hy
  have he (b : ℝ) : proj L (f + b • H) = f + b • H := by rw [map_add,map_smul,hp,hH]
  let u := fun b : ℝ => axis ω r s (f+b • H)
  let v := fun b : ℝ => Jet.unpack s (column ω r s (f+b • H) H)
  have hd (b : ℝ) (hb : b ∈ Set.Icc (-|y|) |y|) (i : ℤ) :
      HasDerivAt (fun x => u x i) (v b i) b :=
    (readRow s i).hasFDerivAt.comp_hasDerivAt b
      (Recovery.shift_deriv (column_derivative h a.irr a.out hL (hn b hb) (he b) hH))
  have hq := strip_path hd (fun b hb => w.strip_each a h hL (hn b hb) (he b) hz)
  simpa only [u,zero_smul,add_zero,H] using hq

theorem stripFactor_pos (a : Assumptions ω τ γ r s) : 0 < stripFactor r s γ := by
  have hp := prefixCost_pos γ
  have hc := prefixSingleFactor_pos (show 0 ≤ r-s by linarith [a.weight])
    (by norm_num : (0:ℝ) < 1/128)
  unfold stripFactor colFactor
  positivity

theorem partial_distance (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hf : ‖f‖ ≤ Shell.small τ C r) (j : ℕ) (hj : N ≤ j) (hj' : j ≤ L) :
    let v := axis ω r s (proj j f) - axis ω r s (proj N f)
    Mem ((1/64:ℝ)/L) v ∧ size ((1/64:ℝ)/L) v ≤
      stripFactor r s γ * w.eps r s * (‖proj j f‖ - ‖proj N f‖) := by
  dsimp only
  induction j, hj using Nat.le_induction with
  | base =>
    rw [sub_self,sub_self,size_zero,mul_zero]
    exact ⟨mem_zero _,le_rfl⟩
  | succ j hj ih =>
    obtain ⟨hi,hi'⟩ := ih (le_trans (Nat.le_succ _) hj')
    obtain ⟨z,hz,he⟩ := increment_formula j f
    have hn : 0 ≤ ‖proj (j+1) f‖ - ‖proj j f‖ := by
      have hh := Wiener.proj_norm j (proj (j+1) f)
      rw [Fit.nested (Nat.le_succ _)] at hh
      exact sub_nonneg.mpr hh
    have hy : ‖proj j f‖ + |‖proj (j+1) f‖ - ‖proj j f‖| ≤ Shell.small τ C r := by
      rw [abs_of_nonneg hn,add_sub_cancel]
      exact (Wiener.proj_norm _ _).trans hf
    have hs := w.segment a h (Nat.succ_pos j) (proj_embed (Nat.le_succ _) f) hz hy
    dsimp only at hs
    rw [← he,abs_of_nonneg hn] at hs
    have hl : (1/64:ℝ)/L ≤ (1/64:ℝ)/(↑(j+1:ℕ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hj')
    have hc := w.displacement a (show (N:ℝ)+1 ≤ (↑(j+1:ℕ):ℝ) by exact_mod_cast Nat.succ_le_succ hj)
    have hu := hs.1.restrict hl
    have hv := (hu.2.trans hs.2).trans (mul_le_mul_of_nonneg_right
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hc (stripFactor_pos a).le)) hn)
    have ht := hu.1.add hi
    rw [sub_add_sub_cancel] at ht
    refine ⟨ht.1,(ht.2.trans (add_le_add hv hi')).trans_eq ?_⟩
    ring

theorem distance (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hL : N ≤ L) (hf : ‖f‖ ≤ t) (ht : t ≤ Shell.small τ C r) (hp : proj L f = f) :
    size ((1/64:ℝ)/L) (axis ω r s f - axis ω r s (proj N f)) ≤
      stripFactor r s γ * w.eps r s * t := by
  have hb := (w.partial_distance a h (hf.trans ht) L hL le_rfl).2
  rw [hp] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (norm_nonneg _)).trans hf)
    (mul_nonneg (stripFactor_pos a).le (w.eps_pos a).le))

end Window
end KAM.II
