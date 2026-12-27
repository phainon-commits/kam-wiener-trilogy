import KAM.Supplement.ExtendPhysical
import KAM.Supplement.PastSlowCoarse
import KAM.Supplement.PastBandJets
import KAM.III.CentralLow
import KAM.III.CentralTruncate
import KAM.III.CellRadius
import KAM.III.CellChart
import KAM.III.CellActual
import KAM.III.CellBoundary
import KAM.III.CellHigh
import KAM.III.CellUniform
import KAM.III.CellConclusion

/-! Quarter-band control from the signed rational estimate for the retained sequence. -/
noncomputable section
namespace KAM.III
open I I.Strip II II.Packet KAM.III.Positive
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω C : ℝ} {hw : Irrational ω} {L N P : ℕ} {F u : Strip.Seq}

theorem low_centralR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hp : h.P j ≤ L) (hq : L ≤ h.Q j)
    (hL : (L:ℝ) ≤ (h.P j:ℝ)^(1.505-b₀)) {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r)
    (ht : ‖f‖ ≤ 1) (he : proj L f = f) :
    centralMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 f)) ≤
      1+(1536+90*unitSlope*Bands.D 2)*residualScale (h.P j) := by
  have hp₀ : 0 < h.P j := ReadyPairs.den_pos hw _
  have hl := hp₀.trans_le hp
  have ha := (Bands.two_liftR h reg j hf hq).1
  rw [he] at ha
  obtain ⟨hv,hv'⟩ := ha.1.restrict (Relative.width_pos hl).le
  have hu := (finite_prefix reg hw (le_refl (0:ℝ)) hl hf he).1
  refine low_field hp₀ hL (on_axis hu (by positivity)) (Jet.unpack_real _ _).2 hv
    (Bands.D_pos _).le ?_
  exact (hv'.trans ha.2).trans (mul_le_of_le_one_right
    (mul_nonneg (Bands.D_pos _).le (by positivity)) ht)

end KAM.III

namespace KAM.III.Central
open KAM.I KAM.I.Strip KAM.II KAM.II.Transfer
open Wiener (X proj)

variable {ω C : ℝ} {hw : Irrational ω} {L : ℕ} {f : X}

theorem truncateR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) (j : ℕ)
    (hp : h.P j ≤ L) (hq : L ≤ h.Q j) (hL : (L:ℝ) ≤ lStar (h.P j))
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f) :
    centralMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 f)) ≤
      centralMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 (proj ⌊High.M (h.P j)⌋₊ f)))+
        truncConstant * (h.P j:ℝ)^(-(0.0365:ℝ)) := by
  let K := ⌊High.M (h.P j)⌋₊
  have hp₀ : 0 < h.P j := ReadyPairs.den_pos hw _
  have hp₁ : 1 ≤ (h.P j:ℝ) := by exact_mod_cast hp₀
  have hl := hp₀.trans_le hp
  obtain ⟨ha,hb,hc⟩ := High.natural_split hp₁
  have hk : 0 < K := ha.trans hb
  have hkp : K ≤ h.P j := Nat.cast_le.mp hc
  have hkl := hkp.trans hp
  have hu := on_axis (finite_prefix reg hw (le_refl (0:ℝ)) hl hf he).1 (by positivity)
  have hv := on_axis (Relative.prefix_solutionR reg hw hf hk) (by positivity)
  have hd := (Bands.two_liftR h reg j hf (hkl.trans hq)).1
  obtain ⟨hd₁,hd₂⟩ := hd.1.restrict (Relative.width_pos hk).le
  have hM := (hd₂.trans hd.2).trans (mul_le_of_le_one_right
    (mul_nonneg (Bands.D_pos _).le (by positivity)) ht)
  have hres := residue_of_solution (n := L) hp₀ hv (Relative.prefix_real ω f K) hd₁ hM
  obtain ⟨hm,hm'⟩ := Bands.displacement_tailR h reg j hf hq (Nat.lt_floor_add_one _).le hkl
  have hw' := ((hm.restrict (Relative.width_pos hl).le).2.trans hm').trans
    (mul_le_of_le_one_right (mul_nonneg (Bands.D_pos _).le (by positivity))
      (((sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)).trans ht))
  unfold Slow.band at hw'
  rw [he] at hw'
  exact (central_perturb hu.mem hv.mem L hres _
    ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans (phase_scale hp₁ hL))).trans
      (add_le_add_right (trunc_scale hp₁ hL) _)

end KAM.III.Central

namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}
open Flow KAM.III.Lattice

variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}
open Wiener (X proj)
open Filter

variable {hw : Irrational ω} {d : ReadyPairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}

theorem choose_radiusR {η : ℝ} (reg : Shell.Regime ω 2 η C r) : ∃ t, Admissible C t := by
  let a := 4*rotationGlobalConstant C
  let b := logTailConstant slowInverseConstant
  let t := min (fastRadius C) (min (1/(|a| + 1)) ((1/32)/(|b| + 1)))
  have hf := fastRadius_posR reg
  have ht : 0 < t := by unfold t; positivity
  have he : t ≤ 1/(|a| + 1) := (min_le_right ..).trans (min_le_left ..)
  have hd : t ≤ (1/32)/(|b| + 1) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨t,ht,min_le_left ..,?_,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self a).trans (le_add_of_nonneg_right zero_le_one)) ht.le).trans
      ((le_div_iff₀ (by positivity)).mp he)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one)) ht.le).trans
    ((le_div_iff₀ (by positivity)).mp hd)

theorem Admissible.sourceR (ht : Admissible C t) (s : StageR d C t j K N)
    (ha : ‖a‖ ≤ t) : SlowSource ω (d.P (j+1)) C (slowLift ω K a) := by
  have hr := rotationGlobalConstant_pos s.reg.positive
  refine ⟨a,?_,s.force_small ha,ha.trans s.one,?_,?_⟩
  · rw [s.split]
    rfl
  · exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans ht.rotate
  exact (mul_le_mul_of_nonneg_left ha (by unfold logTailConstant; positivity)).trans ht.inverse

end KAM.III.Cells

namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}
open Flow KAM.III.Lattice

variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}
open Wiener (X)

theorem chart_heightR {hw : Irrational ω} {d : ReadyPairs hw} {j K : ℕ}
    {F : X} {ξ : Strip.Seq} (s : StageR d C t j K L) (b : Threshold (d.P (j+1)))
    (a : Link ω t K L F ξ) (x : ℝ) (hx : x ∈ Set.Icc 0 (step (d.U (j+1)))) :
    |liftJet (keep (d.U (j+1)) ξ) 0 x| ≤ 3*(d.P (j+1):ℝ)^(-0.5:ℝ) := by
  have w := passage_of_stageR s b
  have e := s.inputs b a
  refine chart_height_generic b.one (root_PR d _) ?_ x hx
  intro y
  have hv := (e.proj.jets w.scale e.start) 0 (by decide) y
  rw [eval_zero,pow_zero,one_mul] at hv
  exact hv.trans (b.chart s.ht.le s.one).le

end KAM.III.Cells

namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}
open Flow KAM.III.Lattice

variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}
open Wiener (X proj)
open Filter

variable {hw : Irrational ω} {d : ReadyPairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}

theorem actualR (s : StageR d C t j K N) (b : Threshold (d.P (j+1)))
    (hp : Large (d.P (j+1))) (hc : Under (d.P (j+1)) jetCost 0.001)
    (hready : Slow.CoarseReady (d.P (j+1))) (a₁ : Link ω t K N a ξ) :
    let U := d.U (j+1)
    let u := slowLift ω K a
    let Z := current ω u ξ
    Actual U ω (d.P (j+1)) t endpointCost u (keep U ξ)
      (it U ω u ξ Z) (idirect U ω u ξ Z) := by
  intro U u Z
  let F := it U ω u ξ Z
  let G := idirect U ω u ξ Z
  have h := s.reduction b a₁
  have r := passage_of_stageR s b
  have e := s.inputs b a₁
  have hr : 0 < 2*Flow.spare N := by linarith [r.room]
  have hF : Mem (2*Flow.spare N) F :=
    ((forget_residue r.Upos e.qpos (transmitted_stripR s b a₁)).plain r.scale).1
  have hG : Mem (2*Flow.spare N) G := ((physical_stripR s b a₁).plain r.scale).1
  have hu := (Relative.prefix_solutionR s.reg hw (s.force_small a₁.low) s.Kpos).mem
  have hk := s.Kpos
  have hr₀ : 0 < (1/32:ℝ)/K := by positivity
  have ht : Under (d.P (j+1)) (jetCost*t) 0.001 :=
    hc.lower (mul_nonneg hc.nn s.ht.le) (mul_le_of_le_one_right hc.nn s.one)
  have hv := (e.proj.plain r.scale).1
  have hper (i : ℤ) : Function.Periodic (value (keep U ξ)) (node U i) := by
    rw [node_eq]
    exact keep_period r.Upos a₁.mem (Relative.width_pos s.Lpos).le i
  have he := physical_from_strips hp (Under.pairR d _) (endpointsR s b a₁) ht
    (lift_jet_diff hr₀ hu 0) hper hr hF hG h.transmitted h.physical
  exact ⟨he,⟨s.ht,s.one⟩,h.periodic,⟨_,hr₀,hu⟩,⟨_,reach_pos s.Lpos,hv⟩,
    ⟨_,hr,hF,hG⟩,h.transmitted,h.physical,chart_heightR s b a₁,
      Slow.coarse_approximationR d s.reg j s.split b hready (s.force_small a₁.low)
        (a₁.low.trans s.one)⟩

end KAM.III.Cells

namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}
open Flow KAM.III.Lattice

variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}
open Wiener (X proj)
open Filter

variable {hw : Irrational ω} {d : ReadyPairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}

theorem scale_existsR (d : ReadyPairs hw) (j : ℕ) (hp : Large (d.P j))
    (hp₁ : 1 < (d.P j:ℝ)) (hL : (d.P j:ℝ)^(1.505-b₀) ≤ L)
    (ht : (L:ℝ) ≤ lStar (d.P j)) :
    ∃ l, Scale (d.P j) (d.U j) L l 0 := by
  let p := (d.P j:ℝ)
  let l := Real.log L / Real.log p
  have h₁ := Real.log_pos hp₁
  have hl := (Real.rpow_pos_of_pos hp.pos _).trans_le hL
  have he : (L:ℝ) = p^l := by
    rw [Real.rpow_def_of_pos hp.pos,show Real.log p*l = Real.log L from mul_div_cancel₀ _ h₁.ne',
      Real.exp_log hl]
  have ho {x y : ℝ} (h : p^x ≤ p^y) : x ≤ y :=
    le_of_not_gt fun ht => h.not_gt (Real.rpow_lt_rpow_of_exponent_lt hp₁ ht)
  have h₂ : p^l ≤ p^(alpha+0.0008) := by
    rw [← he,Real.rpow_add hp.pos]
    exact ht
  exact ⟨l,hp,ReadyPairs.den_pos hw _,(Under.pairR d j).le,root_PR d j,he,ho (hL.trans he.le),
    ho h₂,le_rfl,by norm_num⟩

theorem size_belowR (d : ReadyPairs hw) (j : ℕ) (hp : Large (d.P j))
    (hL : (L:ℝ) ≤ lStar (d.P j)) : L ≤ d.Q j := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine hL.trans (le_trans ?_ (d.Q_bounds j).1)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,lStar,kStar]
  exact ((hp.two.mul ((hp.power _).mul (hp.power _))).relax (by norm_num [fee,alpha])).le

end KAM.III.Cells

namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}
open Flow KAM.III.Lattice

variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}
open Wiener (X proj)
open Filter

variable {hw : Irrational ω} {d : ReadyPairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}

theorem high_truncatedR {R B : ℝ}
    (ht : Admissible C t) (s : StageR d C t j K N)
    (b : Threshold (d.P (j+1))) (hprep : Prepared (d.P (j+1)) R)
    (hnear : NearAtR d C R j) (hB : LowEstimate B)
    (hL : (d.P (j+1):ℝ)^(1.505-b₀) ≤ L) (hmax : (L:ℝ) ≤ lStar (d.P (j+1)))
    (ha : ‖a‖ ≤ t) (hf : proj N a = a) :
    centralMass (d.P (j+1)) L (carrier (L:ℤ) (axis ω r 0 a)) ≤
      1+(B+2)*(1+(L:ℝ)/kStar (d.P (j+1)))*Positive.residualScale (d.P (j+1)) := by
  have hp := hprep.toLarge
  obtain ⟨l,hℓ⟩ := scale_existsR d (j+1) hp hprep.strict hL hmax
  obtain ⟨ξ,hξ⟩ := s.new ha hf
  have act := actualR s b hp hprep.price hprep.ready hξ
  have sg := hnear hℓ act (ht.sourceR s ha)
  obtain ⟨layers,stack⟩ := hprep.levels hℓ.mesh_lo act.data
  have hN := s.Lpos
  have hm := on_axis (hξ.solutionR s) (by positivity)
  have hc : Continuous (Shell.realLift (axis ω r 0 a)) :=
    continuous_iff_continuousAt.mpr fun x => (Shell.axis_lift_deriv hm x).continuousAt
  rw [target_sum]
  simp_rw [carrier_coefficient hm.mem (Jet.unpack_real _ _).2]
  refine from_signed hℓ act.data hprep.endpoint hprep.count hB sg layers stack hc ?_
  intro x
  have he := (s.reduction b hξ).identity x
  rw [act.transmitted.diag] at he
  rw [model,← sub_sub,← sub_sub]
  exact he

end KAM.III.Cells

namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}
open Flow KAM.III.Lattice

variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}
open Wiener (X proj)
open Filter

variable {hw : Irrational ω} {d : ReadyPairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}

theorem uniformR {R B : ℝ} (ht : Admissible C t) (s : StageR d C t j K ⌊High.M (d.P (j+1))⌋₊)
    (b : Threshold (d.P (j+1))) (hprep : Prepared (d.P (j+1)) R)
    (hnear : NearAtR d C R j) (hB : 0 < B) (hwnd : LowEstimate B)
    (hL : d.P (j+1) ≤ L) (hmax : (L:ℝ) ≤ lStar (d.P (j+1)))
    (ha : ‖a‖ ≤ t) (hf : proj L a = a) :
    centralMass (d.P (j+1)) L (carrier (L:ℤ) (axis ω r 0 a)) ≤
      1+totalConstant B*(1+(L:ℝ)/kStar (d.P (j+1)))*(d.P (j+1):ℝ)^(-c₀) := by
  let p := d.P (j+1)
  have hp := hprep.toLarge
  have hq := size_belowR d (j+1) hp hmax
  have hres : 0 ≤ Positive.residualScale p := Real.rpow_nonneg hp.pos.le _
  have hm := base_margin hp L
  have hm₀ := hres.trans hm
  have h₁ := s.force_small ha
  have h₂ := ha.trans s.one
  change _ ≤ 1+totalConstant B*(1+(L:ℝ)/kStar p)*Positive.residualScale p
  rw [mul_assoc (totalConstant B)]
  change _ ≤ 1+totalConstant B*margin p L
  rcases le_total (L:ℝ) ((p:ℝ)^(1.505-b₀)) with hl|hl
  · refine (low_centralR d s.reg (j+1) hL hq hl h₁ h₂ hf).trans ?_
    have hc : lowConstant ≤ totalConstant B := by unfold totalConstant; linarith [Central.trunc_pos]
    exact add_le_add le_rfl (mul_le_mul hc hm hres (total_pos hB).le)
  have hc := Central.truncateR d s.reg (j+1) hL hq hmax h₁ h₂ hf
  let N := ⌊High.M p⌋₊
  have h₃ := high_truncatedR ht s b hprep hnear hwnd hl hmax ((Wiener.proj_norm N a).trans ha)
    (Wiener.proj_idem N a)
  have h₄ := (hp.raise (by norm_num [c₀] : (-(0.0365:ℝ)) ≤ -c₀)).trans hm
  refine hc.trans ((add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ Central.trunc_pos.le)).trans ?_)
  rw [mul_assoc (B+2)]
  change 1+(B+2)*margin p L+Central.truncConstant*margin p L ≤ _
  unfold totalConstant
  linarith only [mul_nonneg low_pos.le hm₀]

end KAM.III.Cells

namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}
open Flow KAM.III.Lattice

variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}
open Wiener (X proj)
open Filter

variable {hw : Irrational ω} {d : ReadyPairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}

theorem central_of_nearR (d : ReadyPairs hw)
    (near : ∀ {C R : ℝ}, Shell.Regime ω 2 d.γ C r → 1 ≤ R → NearLawR d endpointCost R C) :
    CentralLawR d := by
  obtain ⟨C,_,_,hc⟩ := common_regime (by norm_num : (1:ℝ) ≤ 2) d.γ_pos r
  have reg := hc d.data
  obtain ⟨t,ht⟩ := choose_radiusR reg
  obtain ⟨R,hR,hr⟩ := prepared_late
  obtain ⟨B,hB,hb⟩ := low_estimate
  have he := ((late_stagesR d reg).and ((next_topR d).eventually hr)).and (near reg hR)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp he
  refine ⟨t,totalConstant B,ht.pos,total_pos hB,eventually_atTop.mpr ⟨J+1,?_⟩⟩
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨⟨h₁,h₂⟩,hs⟩ := hJ j (by omega)
    intro L hL hm a hf ha
    exact uniformR ht (h₁.2 t ht.pos ht.fast) h₁.1 h₂ hs hB hb hL hm ha hf

end KAM.III.Cells
