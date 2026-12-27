import KAM.Supplement.ShiftJacobi

/-! Uniform integration of the shifted physical force along the original real branch. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III KAM.III.Profile Set
open Wiener (X proj)

theorem shift_path_bound {ω C J : ℝ} {G H : X} {S : ℕ}
    (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω) (hS : 0 < S)
    (hG : proj S G=G) (hH : proj S H=H) (hFit : ‖G‖+‖H‖ ≤ Shell.small 2 C r)
    (hc : SingleCost ω ((1/128:ℝ)/S) J) (y : ℝ) (hy : |y| ≤ 1) :
    ‖Shell.actual ω r 0 (G+y • H)-Shell.actual ω r 0 G‖ ≤
      120*J^2*size (2/S) (Jet.unpack r H) := by
  let f (z : ℝ) := G+z • H
  let u (z : ℝ) := axis ω r 0 (f z)
  have hFit' (z : ℝ) (hz : z ∈ Icc (-|y|) |y|) : ‖f z‖ ≤ Shell.small 2 C r := by
    unfold f
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact (add_le_add_right (mul_le_of_le_one_left (norm_nonneg H) ((abs_le.mpr hz).trans hy)) _).trans hFit
  have hP (z : ℝ) : proj S (f z)=f z := by unfold f; rw [map_add,map_smul,hG,hH]
  have hDeriv (z : ℝ) (hz : z ∈ Icc (-|y|) |y|) :
      HasDerivAt (fun a => Shell.actual ω r 0 (f a)) (column ω r 0 (f z) H) z :=
    Recovery.shift_deriv (column_derivative reg hw le_rfl hS (hFit' z hz) (hP z) hH)
  have hPath := strip_path (u:=u) (v:=fun z => Jet.unpack 0 (column ω r 0 (f z) H)) (t:=y)
    (fun z hz k => (readRow 0 k).hasFDerivAt.comp_hasDerivAt z (hDeriv z hz))
    (fun z hz => column_each reg hw le_rfl hS (hFit' z hz) (hP z) hH hc)
  rw [displacement_norm_zero,map_sub]
  change size 0 (u y-axis ω r 0 G) ≤ _
  have hzero : u 0 = axis ω r 0 G := by simp [u,f]
  rw [← hzero]
  exact ((hPath.1.restrict (by positivity : 0≤(1/64:ℝ)/S)).2.trans hPath.2).trans
    (mul_le_of_le_one_right (by positivity [size_nonneg (2/(S:ℝ)) (Jet.unpack r H)]) hy)

theorem shift_integrated_match {ω C J : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j : ℕ)
    {G H H₀ : X} {S : ℕ} (reg : Shell.Regime ω 2 1 C r) (hS : 0 < S) (hSQ : S ≤ h.Q j)
    (hG : proj S G=G) (hH : proj S H=H) (hH₀ : proj S H₀=H₀)
    (hFit : ‖G‖+‖H‖ ≤ Shell.small 2 C r)
    (hc : SingleCost ω ((1/512:ℝ)/S) J) {M A E : ℝ}
    (hM : size (2/S) (Jet.unpack r H) ≤ M) (hM₀ : size (2/S) (Jet.unpack r H₀) ≤ M)
    (hA : Shell.K 2 C r*(‖G‖+‖H‖) ≤ A) (hE : 0 ≤ E)
    (hErr : ∀ z ∈ Icc (0:ℝ) 1, ∀ i : ℤ,
      ‖(compose (Jet.unpack r H) (axis ω r 0 (G+z • H))-Jet.unpack r H₀) i‖ ≤ E) :
    ‖Shell.actual ω r 0 (G+H)-Shell.actual ω r 0 G-column ω r 0 0 H₀‖ ≤
      1960*J^2*M*A+shiftDampConstant*(h.Q j:ℝ)^2*Real.sqrt (4*M*E) := by
  let f (z : ℝ) := G+z • H
  let q := column ω r 0 0 H₀
  let E₀ := 1960*J^2*M*A+shiftDampConstant*(h.Q j:ℝ)^2*Real.sqrt (4*M*E)
  have hS₀ : 0 < (S:ℝ) := Nat.cast_pos.mpr hS
  have hMzero : 0 ≤ M := (size_nonneg _ _).trans hM
  have hA₀ : 0 ≤ A := (mul_nonneg (Shell.K_pos 2 reg.positive r).le
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hA
  have hFit' (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖f z‖ ≤ ‖G‖+‖H‖ := by
    unfold f
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz.1]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg H) hz.2) _
  have hP (z : ℝ) : proj S (f z)=f z := by unfold f; rw [map_add,map_smul,hG,hH]
  have hq : Jet.unpack 0 q = flat ω (Jet.unpack r H₀) :=
    column_flat reg hw le_rfl hS hH₀
  let R (z : ℝ) := Shell.actual ω r 0 (f z)-z • q
  have hder (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt R (column ω r 0 (f z) H-q) (Icc 0 1) z := by
    have hderF : HasDerivAt (fun y => Shell.actual ω r 0 (f y)) (column ω r 0 (f z) H) z :=
      Recovery.shift_deriv (column_derivative reg hw le_rfl hS ((hFit' z hz).trans hFit) (hP z) hH)
    have hderQ : HasDerivAt (fun y : ℝ => y • q) q z := by
      simpa only [one_smul] using (hasDerivAt_id' z).smul_const q
    exact (hderF.fun_sub hderQ).hasDerivWithinAt
  have hcol (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : ‖column ω r 0 (f z) H-q‖ ≤ E₀ := by
    let u := axis ω r 0 (f z)
    let F := compose (Jet.unpack r H) u
    let F₀ := Jet.unpack r H₀
    let ρ := Sharp.wide S
    let W := Jet.unpack 0 (column ω r 0 (f z) H)
    have hρ : 0 ≤ ρ := by unfold ρ Sharp.wide; positivity
    have hρ₀ : ρ ≤ 2/(S:ℝ) := div_le_div_of_nonneg_right (by norm_num) hS₀.le
    have hρ₁ : ρ ≤ (1/32:ℝ)/S := div_le_div_of_nonneg_right (by norm_num) hS₀.le
    have hSfit := (hFit' z hz).trans hFit
    obtain ⟨hF,hSup,hFlat,hErrCol⟩ := shift_composed_column reg hw hS hSfit (hP z) hH hc
    change Mem ρ F at hF
    have hF₀wide := (force_of_proj r hH₀).1 (2/S)
    have hF₀m : Mem ρ F₀ := (hF₀wide.restrict hρ₀).1
    have hSrc : SupBound ρ (2*M) (F-F₀) := by
      intro x hx
      rw [hF.eval_sub hF₀m hx.le]
      exact (norm_sub_le _ _).trans (by
        linarith only [(hSup x hx).trans hM,(hF₀wide.eval_bound (hx.le.trans hρ₀)).trans hM₀])
    have hFlatErr := shift_flat_residual h j hS hSQ (show 0 ≤ 2*M by positivity) hE
      (hF.sub hF₀m).1 hSrc (hErr z hz)
    rw [shift_flat_sub] at hFlatErr
    have hu := finite_prefix reg hw le_rfl hS hSfit (hP z)
    have hSlope : size ρ (D u) ≤ A := ((hu.1.deriv.restrict hρ₁).2.trans hu.2).trans
      ((mul_le_mul_of_nonneg_left (hFit' z hz) (Shell.K_pos 2 reg.positive r).le).trans hA)
    have hBoth : size 0 (W-flat ω F) ≤ 1960*J^2*M*A := by
      refine hErrCol.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hM (by positivity)) hSlope
        (size_nonneg _ _) (by positivity)
    have hW : Mem 0 (W-flat ω F) := ((shift_unpack_zero_mem _).sub hFlat).1
    have hsum := hW.add hFlatErr.1
    rw [sub_add_sub_cancel] at hsum
    rw [displacement_norm_zero,map_sub,hq]
    exact hsum.2.trans (by
      unfold E₀
      rw [show 4*M*E=2*(2*M)*E by ring]
      exact add_le_add hBoth hFlatErr.2)
  have hfin := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hcol
    (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (1:ℝ) ∈ Icc 0 1)
  simpa [R,f,q,E₀,sub_right_comm] using hfin

end KAM.Supplement
