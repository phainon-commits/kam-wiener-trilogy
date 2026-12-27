import KAM.Supplement.ShiftBackground
import KAM.Supplement.ShiftForce
import KAM.Supplement.ShiftIntegrate

/-! The exact compressed source and its coefficient error on a transported real lift. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Packet KAM.III KAM.III.Profile
open Finset MeasureTheory Set
open scoped ComplexConjugate

theorem shift_dilated_tsum {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    {D d : ℕ} (hD : 0 < D) (f : ℤ → G)
    (hZero : ∀ k, ¬(D:ℤ) ∣ k → f k=0) (hDegree : ∀ j, d<j.natAbs → f (j*(D:ℤ))=0) :
    ∑' k, f k = ∑ j ∈ Wiener.indices d, f (j*(D:ℤ)) := by
  let e (j : ℤ) := j*(D:ℤ)
  have hD₀ : (D:ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : Function.Injective e := fun _ _ h => mul_right_cancel₀ hD₀ h
  rw [← sum_image he.injOn]
  apply tsum_eq_sum
  intro k hk
  by_cases h : (D:ℤ) ∣ k
  · obtain ⟨j,rfl⟩ := h
    rw [mul_comm (D:ℤ) j]
    exact hDegree j (not_le.mp (fun hj => hk (Finset.mem_image.mpr ⟨j,(Wiener.mem_indices _ _).mpr hj,mul_comm _ _⟩)))
  · exact hZero k h

theorem shiftPureSource_eq (ω : ℝ) (P : ℕ) (L : ℝ) (p : Phase) :
    Jet.delta ω (phaseDisplacement P L p)=shiftedPhaseForce ω P P 0 L p := by
  funext k
  rw [Jet.delta_coeff,phaseDisplacement,shiftedPhaseForce]
  split
  next hk => simp only [shiftSourceSign, Nat.cast_zero,zero_div,Complex.ofReal_zero,wave_zero,one_mul,shiftSource,
    Int.ediv_mul_cancel hk,mul_div_assoc]
  next _ => rw [mul_zero]

theorem shiftSource_finite_eval {P D d : ℕ} (hD : 0 < D)
    (ω : ℝ) (s : ℕ) (L : ℝ) (p : Phase) (hp : degree d p) (x : ℝ) :
    eval (shiftedPhaseForce ω P D s L p) x =
      ∑ j ∈ Wiener.indices d, shiftSource ω P L p j * wave j ((D:ℝ)*x+(s:ℝ)/2:ℝ) := by
  unfold eval
  rw [shift_dilated_tsum hD (fun k => shiftedPhaseForce ω P D s L p k*wave k x)
    (fun k hk => by simp [shiftedPhaseForce,hk]) (d:=d) (fun j hj => by
      simp [shiftedPhaseForce_row hD,shiftSource,hp j hj])]
  apply sum_congr rfl
  intro j _
  rw [shiftedPhaseForce_row hD,shiftSourceSign,mul_comm j (D:ℤ),Pure.wave_scale,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,wave_translate]
  ring

theorem shiftSource_finite_size {P D d : ℕ} (hD : 0 < D) (ω : ℝ) (s : ℕ)
    (L : ℝ) (p : Phase) (hp : degree d p) (ρ : ℝ) :
    size ρ (shiftedPhaseForce ω P D s L p)=
      ∑ j ∈ Wiener.indices d, Strip.weight ρ (j*(D:ℤ))*‖shiftSource ω P L p j‖ := by
  unfold size
  rw [shift_dilated_tsum hD _ (fun k hk => by simp [Strip.mass,shiftedPhaseForce,hk]) (d:=d) (fun j hj => by
    simp [Strip.mass,shiftedPhaseForce_row hD,shiftSource,hp j hj])]
  apply sum_congr rfl
  intro j _
  rw [Strip.mass,shiftedPhaseForce_row hD,norm_mul,shiftSourceSign,wave_real,one_mul]

theorem shiftSource_strip_cost {ω Q L : ℝ} {P D d S : ℕ}
    (hP : 0 < P) (hD : 0 < D) (hDP : D ≤ P) (hS : 0 < S) (hDS : P*d ≤ S)
    (hQ : 0 < Q) (hL : Q/2 ≤ L) (hErr : err ω (P:ℤ) ≤ Q⁻¹)
    (s : ℕ) (p : Phase) (hp : degree d p) :
    size (2/S) (shiftedPhaseForce ω P D s L p) ≤ (Real.exp (4*Real.pi)*(2*Real.pi)/(Q/2)^3)*p.cost := by
  have hErr' : err ω (P:ℤ) ≤ (Q/2)⁻¹ := by
    rw [show (Q/2)⁻¹=2*Q⁻¹ by field_simp]
    linarith only [hErr,inv_nonneg.mpr hQ.le]
  have hPcost := phase_force_strip_cost hP hS hDS (half_pos hQ) hL hErr' p hp
  rw [shiftPureSource_eq,shiftSource_finite_size hP ω 0 L p hp] at hPcost
  rw [shiftSource_finite_size hD ω s L p hp]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans hPcost
  unfold Strip.weight
  apply Real.exp_le_exp.mpr
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) P)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hDP) (abs_nonneg _)) (by positivity)

theorem shift_wave_argument (j : ℤ) (x y : ℝ) :
    ‖wave j x-wave j y‖ ≤ 2*Real.pi*|(j:ℝ)| *|x-y| := by
  let q (z : ℝ) := 2*Real.pi*(j:ℝ)*z
  have he (z : ℝ) : wave j z=Complex.exp ((q z:ℂ)*Complex.I) := by
    unfold wave mode q
    push_cast
    congr 1
    ring
  rw [he,he]
  refine (radians_lipschitz _ _).trans_eq ?_
  unfold q
  rw [← mul_sub,abs_mul,abs_mul (2*Real.pi),abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]

theorem shift_wave_add_int (j k : ℤ) (x : ℝ) : wave j (x+k:ℝ)=wave j x := by
  rw [Complex.ofReal_add,wave_translate]
  have hk : wave j ((k:ℝ):ℂ)=1 := by
    rw [← waveR_cast_mul,← Int.cast_mul,show ((j*k:ℤ):ℝ)=((j*k:ℤ):ℝ)*1 by ring,waveR_cast_mul]
    exact wave_one _
  rw [hk,mul_one]

theorem shift_source_window {ε η M L : ℝ} {P D d : ℕ} (hP : 0 < P) (hD : 0 < D)
    (ω : ℝ) (s : ℕ) (p : Phase) (hp : degree d p) (_hM : 0 ≤ M) (hη : 0 ≤ η)
    {h : ℝ → ℝ} (hh : Continuous h) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hCost : size 0 (Jet.delta ω (phaseDisplacement P L p)) ≤ M)
    (hArg : ∀ x : ℝ, Int.fract x ∈ Icc ε (1-ε) →
      |(D:ℝ)*h x+(s:ℝ)/2+(s:ℝ)*(⌊x⌋:ℤ)-(P:ℝ)*x| ≤ η) (i : ℤ) :
    ‖unitCoeff (fun x => eval (shiftedPhaseForce ω P D s L p) (h x)-
      eval (Jet.delta ω (phaseDisplacement P L p)) x) i‖ ≤ M*(2*Real.pi*(d:ℝ)*η+4*ε) := by
  let F (x : ℝ) := eval (shiftedPhaseForce ω P D s L p) (h x)-eval (Jet.delta ω (phaseDisplacement P L p)) x
  have hCont : Continuous F := by
    have hFinite (T k : ℕ) (hT : 0 < T) : Mem 0 (shiftedPhaseForce ω P T k L p) :=
      shift_finite_mem (n:=T*d) (fun _ hj => shiftedPhaseForce_support hT ω P k L p hp _ hj) 0
    unfold F
    rw [shiftPureSource_eq]
    exact ((hFinite D s hD).continuous_eval le_rfl |>.comp hh).sub ((hFinite P 0 hP).continuous_eval le_rfl)
  have hSum : ∑ j ∈ Wiener.indices d, ‖shiftSource ω P L p j‖ ≤ M := by
    rw [shiftPureSource_eq,shiftSource_finite_size hP ω 0 L p hp] at hCost
    simpa only [weight_real,one_mul] using hCost
  have hF (x : ℝ) : F x = ∑ j ∈ Wiener.indices d,
      shiftSource ω P L p j*(wave j ((D:ℝ)*h x+(s:ℝ)/2:ℝ)-wave j ((P:ℝ)*x:ℝ)) := by
    unfold F
    rw [shiftPureSource_eq,shiftSource_finite_eval hD ω s L p hp,shiftSource_finite_eval hP ω 0 L p hp]
    simp only [Nat.cast_zero,zero_div,add_zero,mul_sub,Finset.sum_sub_distrib]
  let B := 2*Real.pi*(d:ℝ)*η
  have hB : 0 ≤ B := by unfold B; positivity
  have hEnv (x : ℝ) : ‖F x‖ ≤ M*(B+2*sawBad ε x) := by
    have hb (j : ℤ) (hj : j ∈ Wiener.indices d) :
        ‖wave j ((D:ℝ)*h x+(s:ℝ)/2:ℝ)-wave j ((P:ℝ)*x:ℝ)‖ ≤ B+2*sawBad ε x := by
      by_cases hx : Int.fract x ∈ Icc ε (1-ε)
      · have hInt : ((s:ℝ)*(⌊x⌋:ℤ))=(((s:ℤ)*⌊x⌋:ℤ):ℝ) := by push_cast; rfl
        rw [sawBad,if_pos hx,mul_zero,add_zero,← shift_wave_add_int j ((s:ℤ)*⌊x⌋) ((D:ℝ)*h x+(s:ℝ)/2),← hInt]
        have hd : |(j:ℝ)| ≤ (d:ℝ) := by
          rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
          exact_mod_cast (Wiener.mem_indices _ _).mp hj
        exact (shift_wave_argument _ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hd (by positivity)) (hArg x hx) (abs_nonneg _) (by positivity))
      · rw [sawBad,if_neg hx,mul_one]
        exact (norm_sub_le _ _).trans (by rw [wave_real,wave_real]; linarith only [hB])
    rw [hF]
    refine (norm_sum_le _ _).trans ?_
    have hs := Finset.sum_le_sum (fun j hj => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hb j hj) (norm_nonneg (shiftSource ω P L p j))))
    rw [← Finset.sum_mul] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hSum (add_nonneg hB (by positivity [sawBad_nonneg ε x])))
  have hBad : IntervalIntegrable (sawBad ε) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Integrable.mono' (g:=fun _ => (1:ℝ)) (by simp) (sawBad_measurable ε).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sawBad_nonneg _ _)]; exact sawBad_le_one _ _)
  have hConst : IntervalIntegrable (fun x : ℝ => M*(B+2*sawBad ε x)) volume 0 1 :=
    (intervalIntegrable_const.add (hBad.const_mul 2)).const_mul M
  unfold unitCoeff
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hc := ((hCont.mul (wave_continuous (-i))).norm.intervalIntegrable (0:ℝ) 1 (μ:=volume))
  have hi := intervalIntegral.integral_mono_on zero_le_one hc hConst (fun x _ => by
    change ‖F x*wave (-i) x‖ ≤ M*(B+2*sawBad ε x)
    rw [norm_mul,wave_real,mul_one]; exact hEnv x)
  refine hi.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const (hBad.const_mul 2),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_sawBad hε hε']
  simp only [sub_zero,one_smul]
  unfold B
  ring

theorem shift_source_coeff {u : Strip.Seq} {ρ : ℝ}
    {F F₀ : Wiener.X} (hρ : 0 ≤ ρ) (hu : Mem ρ u) (hR : RealSeq u)
    {S : ℕ} (hF : Wiener.proj S F=F) (hF₀ : Wiener.proj S F₀=F₀) (i : ℤ) :
    (compose (Jet.unpack r F) u-Jet.unpack r F₀) i =
      unitCoeff (fun x => eval (Jet.unpack r F) (Strip.lift u x)-eval (Jet.unpack r F₀) x) i := by
  let A := Jet.unpack r F
  let B := Jet.unpack r F₀
  have hA := (force_of_proj r hF).1
  have hB := (force_of_proj r hF₀).1
  have hC := (compose_bound hu hρ (hA _)).1
  rw [← (hC.sub (hB ρ)).1.fourier hρ i]
  unfold unitCoeff
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [(hC).eval_sub (hB ρ) (by simpa using hρ),eval_compose hu (hA _) (by simpa using hρ),
    wave_conjugate,Strip.lift,value,Complex.ofReal_add,hR.eval_real]

end KAM.Supplement
