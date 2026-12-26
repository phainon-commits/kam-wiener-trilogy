import KAM.III.VariationMask

/-! The fine mask along the genuine slow physical truncation. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II
open Wiener (X proj)
open Set

private theorem chord_diff_bound {f g : ℝ → ℝ} {d C : ℝ}
    (hd : 0 < d) (h : ∀ x, |f x-g x| ≤ C) (x : ℝ) :
    |(f (x+d)-f x)/d-(g (x+d)-g x)/d| ≤ 2*C/d := by
  rw [show (f (x+d)-f x)/d-(g (x+d)-g x)/d =
    ((f (x+d)-g (x+d))-(f x-g x))/d by ring,
    abs_div,abs_of_pos hd,two_mul]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (h _) (h _))) hd.le

theorem exact_fine_mask_argument {ω ρ : ℝ} {F u : Strip.Seq}
    (hu : Solution ω ρ F u) (hρ : 0 ≤ ρ) {δ η ψ₁ ψ₂ U ν : ℝ}
    (hδ : 0 < δ) (hψ₁ : 0 < ψ₁) (hψ₂ : 0 < ψ₂) (x : ℝ) :
    let B := -(Real.log ψ₂-Real.log ψ₁)/δ
    ((U*δ/ν)*ψ₁)*physicalSlope u x*expChord δ (chordLog u δ x-B)/η =
      (U/ν)*(physicalSlope u (x+δ)*ψ₂-physicalSlope u x*ψ₁)/η := by
  dsimp only
  have hAx : 0 < physicalSlope u x := lt_of_lt_of_le (by norm_num) (physicalSlope_ge hu hρ x)
  have hAx' : 0 < physicalSlope u (x+δ) := lt_of_lt_of_le (by norm_num) (physicalSlope_ge hu hρ (x+δ))
  unfold expChord chordLog logSlope
  rw [show δ*((Real.log (physicalSlope u (x+δ))-Real.log (physicalSlope u x))/δ-
    -(Real.log ψ₂-Real.log ψ₁)/δ) =
    (Real.log (physicalSlope u (x+δ))-Real.log (physicalSlope u x))+
    (Real.log ψ₂-Real.log ψ₁) by field_simp; ring,
    Real.exp_add,Real.exp_sub,Real.exp_sub,Real.exp_log hAx',Real.exp_log hAx,
    Real.exp_log hψ₂,Real.exp_log hψ₁]
  field_simp

theorem paper_variation_quantitative {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (hReg : Shell.Regime ω 2 1 C r) (j : ℕ) {R : ℝ} {N H : ℕ}
    (hR : (h.P (j+1):ℝ)^(0.27:ℝ) ≤ R) (hN : R ≤ (N:ℝ)+1) (hN₀ : 0 < N)
    (hH : (H:ℝ) ≤ (h.P (j+1):ℝ)^(0.49999:ℝ)) (hNH : N ≤ H)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    {a b δ η c K L : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hη : 0 < η) (hc : 0 < c)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hsmall : δ*(10*η/c) ≤ 1/2)
    (B : ℝ) (χ : ℝ → ℝ)
    (hχ : ∀ v, 2 ≤ |v| → χ v = 0)
    (hχlip : ∀ v z, |χ v-χ z| ≤ K*|v-z|)
    (hAlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |physicalSlope (axisPrefix ω f H) x-physicalSlope (axisPrefix ω f H) y| ≤ L*|x-y|)
    (degree blocks : ℕ)
    (hblocks : b-a ≤ (blocks:ℝ)*(((1/32:ℝ)/N)/4))
    (hval : 2*(logTailConstant slowInverseConstant * R^(3-r)*‖f‖)/δ +
      (1/2:ℝ)^degree*(2*δ⁻¹+|B|) ≤ η/c)
    (hder : 2*(logTailConstant slowInverseConstant * R^(4-r)*‖f‖)/δ +
      (4/((1/32:ℝ)/N))*(1/2:ℝ)^degree*(2*δ⁻¹+|B|) ≤ η*R/c)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    partitionVariation (fun x => fineMask χ (physicalSlope (axisPrefix ω f H)) c δ η x
      (chordLog (axisPrefix ω f H) δ x-B)) n u ≤
      (36*K*Real.exp 1)*((blocks:ℝ)*(degree+1)) +
        (K*Real.exp 1)*(10*L+2*R)*(b-a) := by
  let ρ := (1/32:ℝ)/N
  let v := axisPrefix ω f N
  let U := axisPrefix ω f H
  let A := physicalSlope U
  let G := chordSeries v δ B
  let q := fun x => chordLog U δ x-B
  let q' := fun x => chordCurvature U δ x
  let T := 9*η/c
  let E₀ := 2*(logTailConstant slowInverseConstant*R^(3-r)*‖f‖)/δ
  let E₁ := 2*(logTailConstant slowInverseConstant*R^(4-r)*‖f‖)/δ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hH₀ := hN₀.trans_le hNH
  have hρ' : 0 < (1/32:ℝ)/H := by positivity
  have hR0 : 0 ≤ R := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hR
  have hz := (finite_prefix hReg hw le_rfl hN₀ ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (le_refl N) f)).1
  have hU := (finite_prefix hReg hw le_rfl hH₀ ((Wiener.proj_norm _ _).trans hf)
    (proj_embed (le_refl H) f)).1
  have hr : RealSeq v := (Jet.unpack_real _ _).2
  obtain ⟨hG,hGsize,hGval⟩ := chordSeries_spec hρ.le hz.deriv hz.small hr δ B
  rw [abs_of_pos hδ] at hGsize
  have hGval' (x : ℝ) : eval G x = ((chordLog v δ x-B:ℝ):ℂ) := hGval x
  have hAmin (x : ℝ) (_ : x ∈ Icc a b) : 1/2 ≤ A x := physicalSlope_ge hU hρ'.le x
  have hAmax (x : ℝ) (hx : x ∈ Icc a b) : |A x| ≤ 2 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (hAmin x hx))]
    have hb' := (Complex.abs_re_le_norm _).trans
      ((hU.deriv.eval_bound (z := (x:ℂ)) (by simpa using hρ'.le)).trans hU.small)
    change |(eval (D U) x).re| ≤ 1/16 at hb'
    change 1+(eval (D U) x).re ≤ 2
    linarith [(abs_le.mp hb').2]
  have hq (x : ℝ) (_ : x ∈ Icc a b) : HasDerivAt q (q' x) x :=
    (chordLog_hasDeriv hU hρ' δ x).sub_const B
  have hv (x : ℝ) (_ : x ∈ Icc a b) : |q x-(eval G x).re| ≤ E₀ := by
    rw [hGval',Complex.ofReal_re]
    dsimp [q]
    rw [sub_sub_sub_cancel_right]
    exact chord_diff_bound hδ (fun y => (paper_log_tail h hReg j hR hN hH hNH hf y).1) x
  have hv' (x : ℝ) (_ : x ∈ Icc a b) : |q' x-(eval (D G) x).re| ≤ E₁ := by
    have hs := (hG.hasDeriv (z := (x:ℂ)) (by simpa using hρ)).comp_ofReal
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hs
    have hh : HasDerivAt (fun y : ℝ => (eval G y).re) (chordCurvature v δ x) x := by
      have he : (fun y : ℝ => (eval G y).re) = fun y => chordLog v δ y - B :=
        funext (fun y => by rw [hGval',Complex.ofReal_re])
      rw [he]
      exact (chordLog_hasDeriv hz hρ δ x).sub_const B
    have heq : (eval (D G) x).re = chordCurvature v δ x := hd.unique hh
    rw [heq]
    exact chord_diff_bound hδ (fun y => (paper_log_tail h hReg j hR hN hH hNH hf y).2) x
  let E := E₀+(1/2:ℝ)^degree*size ρ G
  let Ke := E₁+(4/ρ)*(1/2:ℝ)^degree*size ρ G
  have hE : 0 ≤ E := by dsimp [E,E₀,logTailConstant]; have := size_nonneg ρ G; positivity
  have hEv : E ≤ η/c := by
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hGsize (by positivity)) _).trans hval
  have hKe : Ke ≤ η*R/c := by
    have h := mul_le_mul_of_nonneg_left hGsize
      (show 0 ≤ (4/ρ)*(1/2:ℝ)^degree by positivity)
    exact (add_le_add_right h E₁).trans hder
  have hlow : 8*η ≤ c*(T-E) := by
    have h := (le_div_iff₀ hc).mp hEv
    have h' : c*T = 9*η := by dsimp [T]; field_simp
    rw [mul_sub,h']
    linarith
  have hM : T+E ≤ 10*η/c := (add_le_add_right hEv T).trans_eq (by dsimp [T]; ring)
  have hδM : δ*(T+E) ≤ 1/2 := (mul_le_mul_of_nonneg_left hM hδ.le).trans hsmall
  have hzero := fineMask_zero hc hδ hη hE hAmin hlow hδM hχ
  have hlip x hx y hy v z hv hz :=
    fineMask_lip hc hδ hη (show 0 ≤ T+E by dsimp [T]; positivity)
      (hδM.trans (by norm_num)) hK hL hAmax hAlip hχlip x hx y hy v z hv hz
  have hresult := analytic_cutoff_variation (n := n) hρ hG hab (show 0 ≤ T by dsimp [T]; positivity)
    (by positivity) (by positivity) (show 0 ≤ E₁ by dsimp [E₁,logTailConstant]; positivity)
    hq hv hv' degree blocks hblocks hzero hlip hum hus
  have hKx : K*c/η*L*Real.exp 1*(T+E) ≤ 10*K*Real.exp 1*L :=
    (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by field_simp)
  have hKq : K*c/η*2*Real.exp 1*Ke ≤ 2*K*Real.exp 1*R :=
    (mul_le_mul_of_nonneg_left hKe (by positivity)).trans_eq (by field_simp)
  refine hresult.trans ?_
  have hb' := mul_le_mul_of_nonneg_right (add_le_add hKx hKq) (sub_nonneg.mpr hab)
  have heq : (blocks:ℝ)*((2*(K*c/η*2*Real.exp 1)*T)*(degree+1)) =
      (36*K*Real.exp 1)*((blocks:ℝ)*(degree+1)) := by dsimp [T]; field_simp; ring
  rw [heq]
  exact (add_le_add_right hb' _).trans_eq (by ring)

end KAM.III



