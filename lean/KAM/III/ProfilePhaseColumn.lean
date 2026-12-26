import KAM.II.ColumnFlat
import KAM.III.Params

/-! The physical phase force through the actual Jacobi column. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)

theorem strip_sup_of_axis {ρ B : ℝ} {u : Strip.Seq} (hρ : 0 < ρ)
    (hu : Mem ρ u) (hd : Mem ρ (D u)) (hr : RealSeq u)
    (hB : ∀ x : ℝ, |(eval u x).re| ≤ B) :
    SupBound ρ (B+ρ*size ρ (D u)) u := by
  intro z hz
  let R := (ρ+|z.im|)/2
  have hR : R < ρ := by unfold R; linarith only [hz]
  have hbase : (z.re:ℂ) ∈ tube R := by
    change |(z.re:ℂ).im| ≤ R
    rw [Complex.ofReal_im,abs_zero]
    unfold R
    positivity
  have hzR : z ∈ tube R := by change |z.im|≤R; unfold R; linarith only [hz]
  have hDeriv (w : ℂ) (hw : w ∈ tube R) :
      HasDerivAt (eval u) (eval (D u) w) w := hu.hasDeriv (hw.trans_lt hR)
  have hDiff := increment (tube_convex R) hDeriv
    (fun w hw => hd.eval_bound (hw.trans hR.le)) hbase hzR
  have hn : ‖z-(z.re:ℂ)‖ = |z.im| := by
    rw [show z-(z.re:ℂ)=(z.im:ℂ)*Complex.I by apply Complex.ext <;> simp]
    simp [Complex.norm_real,Real.norm_eq_abs]
  have hR : ‖eval u (z.re:ℂ)‖ ≤ B := by
    have H := congrArg norm (hr.eval_real z.re)
    rw [Complex.norm_real,Real.norm_eq_abs] at H
    exact H.ge.trans (hB z.re)
  calc
    _ ≤ ‖eval u z-eval u (z.re:ℂ)‖+‖eval u (z.re:ℂ)‖ := by rw [add_comm]; exact norm_le_insert' _ _
    _ ≤ size ρ (D u)*ρ+B := by
      apply add_le_add _ hR
      refine hDiff.trans ?_
      rw [hn]
      exact mul_le_mul_of_nonneg_left hz.le (size_nonneg _ _)
    _ = _ := by ring

theorem phase_force_column {ω C : ℝ} {f H : X} {S : ℕ} {J V : ℝ}
    (reg : Shell.Regime ω 2 1 C r) (hw : Irrational ω) (hS : 0 < S)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hp : proj S f=f) (hH : proj S H=H)
    (hc : SingleCost ω ((1/512:ℝ)/S) J)
    (hU : SupBound ((1/128:ℝ)/S) V (axis ω r 0 f)) :
    let u := axis ω r 0 f
    let F := Jet.unpack r H
    size 0 (Jet.unpack 0 (column ω r 0 f H) - flat ω F) ≤
      J^2*size (2/S) F*(1960*size ((1/128:ℝ)/S) (D u)+120*(S:ℝ)*V) := by
  let ρ := (1/128:ℝ)/S
  let σ := (1/512:ℝ)/S
  let R := (1/64:ℝ)/S
  let u := axis ω r 0 f
  let F := Jet.unpack r H
  let M := size (2/S) F
  let δ := size ρ (D u)
  have hS₀ : (0:ℝ) < S := Nat.cast_pos.mpr hS
  have hS₁ : (1:ℝ) ≤ S := Nat.one_le_cast.mpr hS
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hσ : 0 < σ := by unfold σ; positivity
  have hsep : 2*σ < ρ := by
    dsimp [σ,ρ]
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num) hS₀
  have hρ₁ : ρ ≤ 1 := (div_le_iff₀ hS₀).mpr (by linarith)
  have hheight : 2*ρ ≤ 1/S := by
    dsimp [ρ]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) hS₀.le
  have hρR : ρ ≤ R := div_le_div_of_nonneg_right (by norm_num) hS₀.le
  have hR : R ≤ (1/32:ℝ)/S := div_le_div_of_nonneg_right (by norm_num) hS₀.le
  have huR := shrink_solution (finite_prefix reg hw le_rfl hS hf hp).1 hR
  have hu := shrink_solution huR hρR
  have hF := force_of_proj r hH
  have hreal : RealSeq u := (Jet.unpack_real _ _).2
  have hcomp := source_sup hu hreal hρ hheight hS₀ hF
  obtain ⟨b,hb,hbSize,hbInv,hbZero,hbGap⟩ :=
    slope_reciprocal_small ω (hρ.le.trans hρR) huR.deriv huR.small
  have hSource : SupPair ρ M ((S:ℝ)*M*V) (compose F u) F := by
    have hFr : ρ ≤ 2/(S:ℝ) := div_le_div_of_nonneg_right (by norm_num) hS₀.le
    have hFρ := (hF.1 (2/S)).restrict hFr
    refine ⟨hcomp.1,hFρ.1,hcomp.2,fun z hz => (hF.1 (2/S)).eval_bound (hz.le.trans hFr),?_⟩
    intro z hz
    rw [hcomp.1.eval_sub hFρ.1 hz.le,eval_compose hu.mem (hF.1 _) hz.le]
    have hZ : z ∈ tube (1/S) := hz.le.trans (by linarith)
    have hL : Newton.lift u z ∈ tube (1/S) :=
      (Shell.real_height hu hreal hz).trans (by linarith only [hheight,hz])
    have hDeriv (w : ℂ) (hw : w ∈ tube (1/S)) :
        HasDerivAt (eval F) (eval (D F) w) w :=
      (hF.1 (2/S)).hasDeriv (lt_of_le_of_lt hw (div_lt_div_of_pos_right (by norm_num) hS₀))
    have hBound (w : ℂ) (hw : w ∈ tube (1/S)) : ‖eval (D F) w‖ ≤ (S:ℝ)*M := by
      have h := (hF.1 (2/S)).derivative (one_div_pos.mpr hS₀)
      rw [show 2/(S:ℝ)-1/S = 1/S by ring,show (1/(S:ℝ))⁻¹ = S by rw [one_div,inv_inv]] at h
      exact (h.1.eval_bound hw).trans h.2
    refine (increment (tube_convex _) hDeriv hBound hZ hL).trans ?_
    rw [Newton.lift,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (hU z hz) (by positivity [size_nonneg (2/(S:ℝ)) F])
  have hSlope : Pair ρ 2 δ (Newton.slope u) unit := by
    refine ⟨mem_slope hu.deriv,unit_mem _,slope_size hu.deriv hu.small,by rw [unit_size]; norm_num,?_⟩
    rw [Newton.slope,add_sub_cancel_left]
  have hRecip : Pair ρ 2 (6*δ) b unit := by
    refine ⟨(hb.restrict hρR).1,unit_mem _,(hb.restrict hρR).2.trans hbSize,by rw [unit_size]; norm_num,?_⟩
    -- Obtain the multiplier bound directly on the narrower strip.
    obtain ⟨c,hc,hcSize,hcInv,_,hcGap⟩ := slope_reciprocal_small ω hρ.le hu.deriv hu.small
    have hEq : b=c := by
      have hj := (mem_slope hu.deriv).product ((mem_slope hu.deriv).translate_bound ω).1 hρ.le
      have hbm := (hb.restrict hρR).1
      have hJ : Mem ρ (jacobi ω u) := hj.1
      calc
        b = conv b unit := by rw [conv_comm,unit,unit_conv]
        _ = conv b (conv (jacobi ω u) c) := by rw [hcInv]
        _ = conv (conv b (jacobi ω u)) c :=
          (conv_assoc (weight_pos ρ) (weight_add hρ.le) hbm.summable hJ.summable hc.summable).symm
        _ = c := by rw [conv_comm b,hbInv,unit,unit_conv]
    rwa [hEq]
  have h0 : Newton.slope (0:Strip.Seq) = unit := by
    rw [Newton.slope,show D 0 = 0 from map_zero (Coeff.diagonal mode),add_zero]
  have hSlope0 : Pair ρ 2 δ (Newton.slope u) (Newton.slope 0) := h0.symm ▸ hSlope
  have hh := response_pair hSlope0 hRecip hbZero (by rw [unit_at_zero,norm_one]; norm_num)
    hSource reg.dio reg.tau reg.gamma hσ hsep hρ₁ hc
  have hId := column_jacobi reg hw le_rfl hS hf hp hH hb hbInv hbZero
  rw [flat_response] at hh
  dsimp only
  rw [hId]
  exact (((hh.left.sub hh.right).1.restrict (by linarith : 0 ≤ ρ-σ-σ)).2.trans hh.gap).trans_eq (by ring)

end KAM.III.Profile
