import KAM.II.LiftDerivative
import KAM.II.RealPrefix
import KAM.II.Base

/-! The exact column at zero. -/
noncomputable section
namespace KAM.II
open KAM.I Strip Newton
open Wiener (X proj)
variable {ω τ γ C r s : ℝ} {N L : ℕ}

def Hidden.v (ω r s : ℝ) (f : X) (i : Hidden N) := column ω r s f i.H

theorem flat_jacobi (ω : ℝ) : jacobi ω 0 = unit := by
  have h₀ : D 0 = 0 := map_zero (Coeff.diagonal mode)
  have ht : translate ω unit = unit := by
    funext k
    by_cases hk : k = 0
    · simp [hk,translate,wave,mode]
    simp [translate,unit,spike,hk]
  rw [jacobi,Newton.slope,h₀,add_zero,ht,unit,unit_conv]

theorem flat_response (ω : ℝ) (F : Strip.Seq) :
    JacobiResponse ω 0 unit F = inverse false ω (inverse true ω F) := by
  have h₀ : D 0 = 0 := map_zero (Coeff.diagonal mode)
  have hu (g : Strip.Seq) : conv unit g = g := unit_conv _
  have hm (g : Strip.Seq) : solveMinus ω g 0 = 0 := inverse_zero true _ _
  have hp (g : Strip.Seq) : solvePlus ω g 0 = 0 := inverse_zero false _ _
  simp only [JacobiResponse,Newton.slope,h₀,add_zero,hu,centeredProduct,adjusted,hm,hp,neg_zero,
    zero_div,zero_smul,sub_zero]
  rfl

theorem column_flat (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L) {H : X} (hH : proj L H = H) :
    Jet.unpack s (column ω r s 0 H) =
      inverse false ω (inverse true ω (Jet.unpack r H)) := by
  have hz : axis ω r s 0 = 0 := by rw [axis,Shell.actual_zero hw,map_zero]
  have hp : ‖(0:X)‖ ≤ Shell.small τ C r := by rw [norm_zero]; exact
    (Shell.small_pos τ h.positive r).le
  have he := column_jacobi h hw hs hL hp (map_zero _) hH (unit_mem _)
    (by rw [hz,flat_jacobi,unit,unit_conv]) (by rw [unit_at_zero,norm_one]; norm_num)
  rw [hz,compose_zero le_rfl ((force_of_proj r hH).1 0),flat_response] at he
  exact he

theorem flat_row (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L) {H : X} (hH : proj L H = H) (i : ℤ) :
    ‖(column ω r s 0 H).val i‖ =
      Wiener.weight s i / Wiener.weight r i * (chord ω i)⁻¹ ^ 2 * ‖H.val i‖ := by
  by_cases hi : i = 0
  · rw [hi,(column ω r s 0 H).property.1,H.property.1,norm_zero,mul_zero]
  have he := congrArg norm (congrFun (column_flat h hw hs hL hH) i)
  rw [inverse_norm _ _ _ hi,inverse_norm _ _ _ hi] at he
  change ‖(column ω r s 0 H).val i / (Wiener.weight s i:ℂ)‖ =
    _ * (_ * ‖H.val i / (Wiener.weight r i:ℂ)‖) at he
  rw [norm_div,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Wiener.weight_pos s i).le,
    Real.norm_of_nonneg (Wiener.weight_pos r i).le] at he
  rw [(div_eq_iff (Wiener.weight_pos s i).ne').mp he]
  ring

theorem flat_gain (ω r s : ℝ) (hL : 0 < L) :
    Wiener.weight s L / Wiener.weight r L * (chord ω L)⁻¹ ^ 2 = Strip.K ω (r-s) L := by
  rw [Wiener.weight_of_nat hL,Wiener.weight_of_nat hL,Strip.K,
    neg_sub,Real.rpow_sub (by positivity),inv_pow,div_eq_mul_inv _ ((chord ω L)^2)]

theorem cosine_gain (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hL : 0 < L) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖column ω r s 0 (cosine L z hz)‖ = Strip.K ω (r-s) L := by
  let H := cosine L z hz
  have he (i : ℤ) : ‖(column ω r s 0 H).val i‖ = Strip.K ω (r-s) L * ‖H.val i‖ := by
    rw [flat_row h hw hs hL (cosine_proj hL z hz)]
    by_cases hp : i = (L:ℤ)
    · rw [hp,flat_gain _ _ _ hL]
    by_cases hn : i = -(L:ℤ)
    · rw [hn,Wiener.weight_neg,Wiener.weight_neg,chord_neg,flat_gain _ _ _ hL]
    simp [H,cosine_apply hL,hp,hn]
  change ‖(column ω r s 0 H).val‖ = _
  rw [Wiener.norm_eq,tsum_congr he,tsum_mul_left,← Wiener.norm_eq,
    show ‖H.val‖ = 1 from cosine_norm hL z hz,mul_one]

theorem column_rho (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r) (N : ℕ) :
    rho ω (r-s) N = ⨆ i : Hidden N, ‖Hidden.v ω r s 0 i‖ := by
  have he (i : Hidden N) : ‖Hidden.v ω r s 0 i‖ = Strip.K ω (r-s) i.L :=
    cosine_gain h a.irr a.out i.pos i.z i.unit
  have hub (i : Hidden N) : ‖Hidden.v ω r s 0 i‖ ≤ rho ω (r-s) N := by
    rw [he]
    exact a.le_rho i.high
  have hb : BddAbove (Set.range (fun i : Hidden N => ‖Hidden.v ω r s 0 i‖)) :=
    ⟨_,Set.forall_mem_range.mpr hub⟩
  refine le_antisymm (ciSup_le ?_) (ciSup_le hub)
  intro q
  split
  · rename_i hq
    let i : Hidden N := ⟨q,by exact_mod_cast hq,1,norm_one⟩
    exact (he i).symm.le.trans (le_ciSup hb i)
  · let i : Hidden N := ⟨N+1,by omega,1,norm_one⟩
    exact (norm_nonneg _).trans (le_ciSup hb i)

theorem column_at (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    {t : ℝ} (ht : t ≤ Shell.small τ C r) (i : Hidden N) (x : X) (hx : ‖x‖ ≤ t)
    (hp : proj i.L x = x) :
    HasDerivAt (fun y : ℝ => Shell.actual ω r s (x + y • i.H)) (Hidden.v ω r s x i) 0 :=
  column_derivative h a.irr a.out i.pos (hx.trans ht) hp (cosine_proj i.pos i.z i.unit)

end KAM.II
