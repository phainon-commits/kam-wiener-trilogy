import KAM.Supplement.ShiftDirect

/-! The direct phase force construction with a general positive divisor constant. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer KAM.III KAM.III.Profile Set
open Wiener (X proj)

theorem wide_phase_force_column {ω γ C : ℝ} {f H : X} {S : ℕ} {J V : ℝ}
    (reg : Shell.Regime ω 2 γ C r) (hw : Irrational ω) (hS : 0 < S)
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

theorem wide_integrate_phase_force {ω γ C J A B : ℝ} {G H : X} {S : ℕ}
    (reg : Shell.Regime ω 2 γ C r) (hw : Irrational ω) (hS : 0 < S)
    (hG : proj S G=G) (hH : proj S H=H) (hFit : ‖G‖+‖H‖ ≤ Shell.small 2 C r)
    (hc₁ : SingleCost ω ((1/128:ℝ)/S) J) (hc₂ : SingleCost ω ((1/512:ℝ)/S) J)
    (hAxis : ∀ x : ℝ, |Shell.realLift (axis ω r 0 G) x-x| ≤ B)
    (hMass : Shell.K 2 C r*(‖G‖+‖H‖) ≤ A) :
    let M := size (2/S) (Jet.unpack r H)
    let V := B+120*J^2*M+((1/128:ℝ)/S)*A
    ‖Shell.actual ω r 0 (G+H)-Shell.actual ω r 0 G-column ω r 0 0 H‖ ≤
      J^2*M*(1960*A+120*(S:ℝ)*V) := by
  let ρ := (1/128:ℝ)/S
  let M := size (2/S) (Jet.unpack r H)
  let V := B+120*J^2*M+ρ*A
  let f (y : ℝ) := G+y • H
  let u (y : ℝ) := axis ω r 0 (f y)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hR : ρ ≤ (1/32:ℝ)/S := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hM : 0 ≤ M := size_nonneg _ _
  have hA : 0 ≤ A := (mul_nonneg ((Shell.K_pos 2 reg.positive r).le) (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hMass
  have hFit' (y : ℝ) (hy : |y| ≤ 1) : ‖f y‖ ≤ ‖G‖+‖H‖ := by
    unfold f
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg H) hy) _
  have hProj (y : ℝ) : proj S (f y)=f y := by dsimp [f]; rw [map_add,map_smul,hG,hH]
  have hDeriv (y : ℝ) (hy : |y|≤1) :
      HasDerivAt (fun z => Shell.actual ω r 0 (f z)) (column ω r 0 (f y) H) y :=
    Recovery.shift_deriv (column_derivative reg hw le_rfl hS ((hFit' y hy).trans hFit) (hProj y) hH)
  have hAxisGap (y : ℝ) (hy : |y| ≤ 1) :
      ‖Shell.actual ω r 0 (f y)-Shell.actual ω r 0 G‖ ≤ 120*J^2*M := by
    have hPath := strip_path (u:=u) (v:=fun z => Jet.unpack 0 (column ω r 0 (f z) H)) (t:=y)
      (fun z hz k => (readRow 0 k).hasFDerivAt.comp_hasDerivAt z
        (hDeriv z ((abs_le.mpr hz).trans hy)))
      (fun z hz => column_each reg hw le_rfl hS
        ((hFit' z ((abs_le.mpr hz).trans hy)).trans hFit) (hProj z) hH hc₁)
    rw [displacement_norm_zero,map_sub]
    change size 0 (u y-axis ω r 0 G) ≤ _
    have hzero : u 0 = axis ω r 0 G := by simp [u,f]
    rw [← hzero]
    exact ((hPath.1.restrict (by positivity : 0≤(1/64:ℝ)/S)).2.trans hPath.2).trans
      (mul_le_of_le_one_right (by positivity) hy)
  have hProfile (y : ℝ) (hy : |y| ≤ 1) :
      SupBound ρ V (u y) ∧ size ρ (D (u y)) ≤ A := by
    obtain ⟨hh,hd⟩ := finite_prefix reg hw le_rfl hS ((hFit' y hy).trans hFit) (hProj y)
    have hsol := shrink_solution hh hR
    have hD := ((hh.deriv.restrict hR).2.trans hd).trans
      ((mul_le_mul_of_nonneg_left (hFit' y hy) ((Shell.K_pos 2 reg.positive r).le)).trans hMass)
    have hU := strip_sup_of_axis hρ hsol.mem hsol.deriv (Jet.unpack_real _ _).2 (B:=B+120*J^2*M)
      (fun x => by
        have H := (displacement_sup_of_norm (f:=f y) (g:=G) x).trans (hAxisGap y hy)
        change |Shell.realLift (u y) x-Shell.realLift (axis ω r 0 G) x| ≤ _ at H
        have hh : (eval (u y) x).re =
            (Shell.realLift (u y) x-Shell.realLift (axis ω r 0 G) x)+
              (Shell.realLift (axis ω r 0 G) x-x) := by unfold Shell.realLift; ring
        rw [hh]
        exact ((abs_add_le _ _).trans (add_le_add H (hAxis x))).trans_eq (by ring))
    exact ⟨fun z hz => (hU z hz).trans (add_le_add_right (mul_le_mul_of_nonneg_left hD hρ.le) _),hD⟩
  let q := column ω r 0 0 H
  let R (y : ℝ) := Shell.actual ω r 0 (f y) - y • q
  have hWithin (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt R (column ω r 0 (f y) H-q) (Icc 0 1) y := by
    have ha : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
    have hq : HasDerivAt (fun z : ℝ => z • q) q y := by
      simpa only [one_smul] using (hasDerivAt_id' y).smul_const q
    exact ((hDeriv y ha).fun_sub hq).hasDerivWithinAt
  have hBound (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      ‖column ω r 0 (f y) H-q‖ ≤ J^2*M*(1960*A+120*(S:ℝ)*V) := by
    have ha : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
    obtain ⟨hSup,hSl⟩ := hProfile y ha
    have h := wide_phase_force_column reg hw hS ((hFit' y ha).trans hFit) (hProj y) hH hc₂ hSup
    rw [displacement_norm_zero,map_sub]
    unfold q
    rw [column_flat reg hw le_rfl hS hH]
    exact h.trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))
  have hfin := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hWithin hBound
    (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (1:ℝ) ∈ Icc 0 1)
  simpa [R,f,q,sub_right_comm,M,V,ρ] using hfin

theorem wide_shift_direct_force {ω γ C Q L J : ℝ} {P d S : ℕ}
    (reg : Shell.Regime ω 2 γ C r) (hw : Irrational ω)
    (hP : 0 < P) (hQ : 0 < Q) (hL : Q / 2 ≤ L) (hS : 0 < S) (hDS : P*d ≤ S)
    (herr : err ω (P:ℤ) ≤ Q⁻¹) (p : Phase) (hdeg : degree d p)
    (hFit : 2*Real.pi*(P:ℝ)^r/(Q/2)^3*p.cost ≤ Shell.small 2 C r)
    (hc₁ : SingleCost ω ((1/128:ℝ)/S) J) (hc₂ : SingleCost ω ((1/512:ℝ)/S) J) :
    ∃ G : X, Jet.unpack r G = Jet.delta ω (phaseDisplacement P L p) ∧ proj (P*d) G=G ∧
      ‖G‖ ≤ 2*Real.pi*(P:ℝ)^r/(Q/2)^3*p.cost ∧
      ∀ x : ℝ,
        |Shell.realLift (axis ω r 0 G) x-x-p.val ((P:ℝ)*x)/(2*Real.pi*L)| ≤
          let M := (Real.exp (4*Real.pi)*(2*Real.pi)/(Q/2)^3)*p.cost
          let A := Shell.K 2 C r*(2*Real.pi*(P:ℝ)^r/(Q/2)^3*p.cost)
          J^2*M*(1960*A+120*(S:ℝ)*(120*J^2*M+((1/128:ℝ)/S)*A)) := by
  let C₀ := 2*Real.pi*(P:ℝ)^r/(Q/2)^3*p.cost
  let M := (Real.exp (4*Real.pi)*(2*Real.pi)/(Q/2)^3)*p.cost
  let A := Shell.K 2 C r*C₀
  have hQ' : 0 < Q/2 := by positivity
  have hErr : err ω (P:ℤ) ≤ (Q/2)⁻¹ := by
    have he : (Q/2)⁻¹=2*Q⁻¹ := by field_simp
    rw [he]
    linarith only [herr, inv_nonneg.mpr hQ.le]
  obtain ⟨G,hG,hGp,_,hmass⟩ := phase_force_pack hP hQ' hL hErr p hdeg
  have hSproj : proj S G=G := by simpa only [hGp] using proj_embed hDS G
  have hM : size (2/S) (Jet.unpack r G) ≤ M := by
    rw [hG]
    exact phase_force_strip_cost hP hS hDS hQ' hL hErr p hdeg
  have hM₀ : 0 ≤ M := by unfold M; positivity [p.cost_nonneg]
  have hA : 0 ≤ A := by
    unfold A C₀
    positivity [Shell.K_pos 2 reg.positive r, p.cost_nonneg]
  have h0 : Shell.actual ω r 0 0 = 0 := Shell.actual_zero hw r 0
  have hv0 : ∀ x : ℝ, |Shell.realLift (axis ω r 0 0) x-x| ≤ 0 := by
    intro x
    simp [axis, h0, Shell.realLift, eval]
  have hi := wide_integrate_phase_force reg hw hS (G:=0) (H:=G) (A:=A) (B:=0)
    (map_zero _) hSproj (by simpa only [norm_zero,zero_add] using hmass.trans hFit)
    hc₁ hc₂ hv0 (by
      simp only [norm_zero,zero_add]
      exact mul_le_mul_of_nonneg_left hmass (Shell.K_pos 2 reg.positive r).le)
  let M' := size (2/S) (Jet.unpack r G)
  let R := Shell.actual ω r 0 G-column ω r 0 0 G
  have hR : ‖R‖ ≤ J^2*M'*(1960*A+120*(S:ℝ)*(120*J^2*M'+((1/128:ℝ)/S)*A)) := by
    simpa only [M', R,zero_add,h0,sub_zero] using hi
  have hRM : ‖R‖ ≤ J^2*M*(1960*A+120*(S:ℝ)*(120*J^2*M+((1/128:ℝ)/S)*A)) := by
    have hM'₀ : 0 ≤ M' := size_nonneg _ _
    have hj : J^2*M' ≤ J^2*M := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    have hv : 120*J^2*M'+((1/128:ℝ)/S)*A ≤ 120*J^2*M+((1/128:ℝ)/S)*A := by
      have h := mul_le_mul_of_nonneg_left hj (show 0 ≤ (120:ℝ) by norm_num)
      linarith only [h]
    have he : 1960*A+120*(S:ℝ)*(120*J^2*M'+((1/128:ℝ)/S)*A) ≤
        1960*A+120*(S:ℝ)*(120*J^2*M+((1/128:ℝ)/S)*A) :=
      add_le_add (le_refl (1960*A)) (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 120*(S:ℝ)))
    exact hR.trans (mul_le_mul hj he (by positivity) (by positivity))
  have hFlat := column_flat reg hw le_rfl hS hSproj
  change Jet.unpack 0 (column ω r 0 0 G)=flat ω (Jet.unpack r G) at hFlat
  rw [hG,flat_delta_identity hw (phaseDisplacement_zero P L p)] at hFlat
  refine ⟨G,hG,hGp,hmass,fun x => ?_⟩
  have he : (eval (Jet.unpack 0 R) x).re =
      Shell.realLift (axis ω r 0 G) x-x-p.val ((P:ℝ)*x)/(2*Real.pi*L) := by
    unfold R
    rw [map_sub,Jet.eval_sub (shift_unpack_zero_mem _) (shift_unpack_zero_mem _) le_rfl,
      Complex.sub_re,hFlat,eval_phase_displacement hP L p hdeg x]
    unfold Shell.realLift axis
    ring
  rw [← he]
  exact (shift_displacement_read_le R x).trans hRM

end KAM.Supplement
