import KAM.Supplement.ShiftPair
import KAM.Supplement.RiskPair
import KAM.III.ProfileRealizationTruncate

/-! Zero observed force at the next quadratic jump, with an arbitrary Diophantine constant. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Recovery KAM.III KAM.III.Profile Filter Set
open Wiener (X proj)
open scoped Topology

def shiftDelayInverse (γ : ℝ) : ℝ := diophCost 2*512^2/γ

theorem shift_delay_single_cost {ω γ : ℝ} (a : Assumptions ω 2 γ r 0)
    {U : ℕ} (hU : 0 < U) {c : ℝ} (hc : (1/512:ℝ) ≤ c) :
    SingleCost ω (c/U) (shiftDelayInverse γ*(U:ℝ)^2) := by
  have hpos : 0 < c := (by norm_num : (0:ℝ)<1/512).trans_le hc
  have hU₀ : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hσ : 0 < c/(U:ℝ) := div_pos hpos hU₀
  intro ρ M f hsep _ hf hSup
  have hρ : 0 < ρ := hσ.trans hsep
  have hEnergy := energy_open hρ (fun _ _ hlt => (hf.restrict hlt.le).1) hSup
  have hM : 0 ≤ M := (norm_nonneg _).trans (hSup 0 (by simpa using hρ))
  have hC : diophCost 2*(c/(U:ℝ))^(-(2:ℝ))/γ ≤ shiftDelayInverse γ*(U:ℝ)^2 := by
    have hp := Real.rpow_le_rpow_of_nonpos (show 0 < (1/512:ℝ)/U by positivity)
      (div_le_div_of_nonneg_right hc hU₀.le) (by norm_num : (-(2:ℝ))≤0)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (diophCost_pos (by norm_num)).le) a.pos.le).trans_eq ?_
    unfold shiftDelayInverse
    rw [Real.rpow_neg (by positivity),Real.rpow_two,← inv_pow,inv_div,div_pow]
    ring
  have hPlus := (a.divisor.inverse_bound (by norm_num) a.pos hσ hEnergy false).2
  have hMinus := (a.divisor.inverse_bound (by norm_num) a.pos hσ hEnergy true).2
  exact ⟨hPlus.trans (mul_le_mul_of_nonneg_right hC hM),hMinus.trans (mul_le_mul_of_nonneg_right hC hM)⟩

theorem shift_delay_linear {ω : ℝ} (hw : Irrational ω) (u : CF.Pair ω)
    (hJump : (u.q:ℝ)^2 ≤ u.Q) (hu : u.q < u.Q) :
    (u.q:ℝ)^(4-r) ≤ 4*Real.pi^2*Strip.K ω r u.q := by
  have hq := u.qpos
  have hqn : 0 < u.q := Nat.cast_pos.mp hq
  have hc : 0 < chord ω u.q := chord_pos hw (by exact_mod_cast hqn.ne')
  have hProd : (u.q:ℝ)^2*chord ω u.q ≤ 2*Real.pi :=
    (mul_le_mul_of_nonneg_right hJump hc.le).trans (u.chord_pair hu).2
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (u.q:ℝ)^2*chord ω u.q) hProd 2
  unfold Strip.K
  rw [show (4:ℝ)-r=4+(-r) by ring,Real.rpow_add hq,Real.rpow_ofNat]
  have hc₂ : 0 < chord ω u.q^2 := sq_pos_of_pos hc
  rw [← mul_div_assoc,le_div_iff₀ hc₂]
  calc
    _ = (u.q:ℝ)^(-r)*((u.q:ℝ)^2*chord ω u.q)^2 := by ring
    _ ≤ (u.q:ℝ)^(-r)*(2*Real.pi)^2 := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hq.le (-r))
    _ = _ := by ring

def shiftDelayError (γ : ℝ) : ℝ :=
  4*Real.pi^2*(635000*120*Real.exp (8*Real.pi))*shiftDelayInverse γ^4

theorem shiftDelayError_nonneg (γ : ℝ) : 0 ≤ shiftDelayError γ := by unfold shiftDelayError; positivity

theorem shift_delay_column_gap {ω γ C t : ℝ} (a : Assumptions ω 2 γ r 0)
    (reg : Shell.Regime ω 2 γ C r) (ht : t ≤ Shell.small 2 C r) {N : ℕ} (i : Hidden N)
    (z : ℝ) (hz : |z| ≤ t) :
    4*Real.pi^2*‖Hidden.v ω r 0 (z • i.H) i-Hidden.v ω r 0 0 i‖ ≤
      shiftDelayError γ*(i.L:ℝ)^(9-2*r)*|z| := by
  let L := i.L
  let J := shiftDelayInverse γ*(L:ℝ)^2
  let M := size (2/L) (Jet.unpack r i.H)
  let f (x : ℝ) := x • i.H
  let path (x : ℝ) := axis ω r 0 (f x)
  let v (x : ℝ) := Jet.unpack 0 (column ω r 0 (f x) i.H)
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr i.pos
  have h₁ : SingleCost ω ((1/128:ℝ)/L) J := shift_delay_single_cost a i.pos (by norm_num)
  have h₂ : SingleCost ω ((1/512:ℝ)/L) J := shift_delay_single_cost a i.pos le_rfl
  have hH : proj L i.H=i.H := cosine_proj i.pos i.z i.unit
  have hf (x : ℝ) : proj L (f x)=f x := by unfold f; rw [map_smul,hH]
  have hfit (x : ℝ) (hx : |x| ≤ t) : ‖f x‖ ≤ Shell.small 2 C r := by
    unfold f
    rw [norm_smul,Real.norm_eq_abs,show ‖i.H‖=1 from cosine_norm i.pos i.z i.unit,mul_one]
    exact hx.trans ht
  have hder (x : ℝ) (hx : |x| ≤ t) :
      HasDerivAt (fun y => Shell.actual ω r 0 (f y)) (column ω r 0 (f x) i.H) x := by
    have hh := column_derivative reg a.irr le_rfl i.pos (hfit x hx) (hf x) hH
    simpa only [f,zero_add] using Recovery.shift_deriv (f:=(0:X)) (z:=x) (H:=i.H)
      (u:=Shell.actual ω r 0) (by simpa only [zero_add,f] using hh)
  have hPath := strip_path (u:=path) (v:=v) (t:=z)
    (fun x hx k => (readRow 0 k).hasFDerivAt.comp_hasDerivAt x (hder x ((abs_le.mpr hx).trans hz)))
    (fun x hx => column_each reg a.irr le_rfl i.pos (hfit x ((abs_le.mpr hx).trans hz)) (hf x) hH h₁)
  have hp : size ((1/64:ℝ)/L) (axis ω r 0 (f z)-axis ω r 0 0) ≤ 120*J^2*M*|z| := by
    simpa only [path,f,zero_smul,M] using hPath.2
  have hSm0 : ‖(0:X)‖ ≤ Shell.small 2 C r := by
    simpa only [norm_zero] using ((abs_nonneg z).trans hz).trans ht
  have hdiff := column_gap reg a.irr le_rfl i.pos (hfit z hz) (hf z) hSm0 (map_zero _) hH h₂
  have hCol : ‖Hidden.v ω r 0 (z • i.H) i-Hidden.v ω r 0 0 i‖ ≤
      (635000*120*Real.exp (8*Real.pi))*J^4*(L:ℝ)^(1-2*r)*|z| := by
    rw [displacement_norm_zero]
    change size 0 (Jet.unpack 0 (column ω r 0 (f z) i.H-column ω r 0 0 i.H)) ≤ _
    refine ((hdiff.1.restrict (by positivity : 0 ≤ (1/256:ℝ)/L)).2.trans hdiff.2).trans ?_
    have hSource : M ≤ Real.exp (4*Real.pi)*(L:ℝ)^(-r) := cosine_source r i.pos i.z i.unit
    have hM : 0 ≤ M := size_nonneg _ _
    calc
      _ ≤ (635000*J^2*M*L)*(120*J^2*M*|z|) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (635000*120)*J^4*(L:ℝ)*(M^2)*|z| := by ring
      _ ≤ (635000*120)*J^4*(L:ℝ)*(Real.exp (4*Real.pi)*(L:ℝ)^(-r))^2*|z| := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (size_nonneg _ _) hSource 2) (by positivity)) (abs_nonneg _)
      _ = _ := by
        have hExp : (Real.exp (4*Real.pi))^2=Real.exp (8*Real.pi) := by rw [sq,← Real.exp_add]; congr 1; ring
        have hPow : (L:ℝ)*((L:ℝ)^(-r))^2=(L:ℝ)^(1-2*r) := by
          rw [← Real.rpow_natCast ((L:ℝ)^(-r)) 2,← Real.rpow_mul hL.le]
          conv_lhs => lhs; rw [← Real.rpow_one (L:ℝ)]
          rw [← Real.rpow_add hL]
          congr 1
          push_cast
          ring
        rw [mul_pow (Real.exp (4*Real.pi)) ((L:ℝ)^(-r)),hExp]
        linear_combination (635000*120*J^4*Real.exp (8*Real.pi)*|z|)*hPow
  refine (mul_le_mul_of_nonneg_left hCol (by positivity : 0≤4*Real.pi^2)).trans_eq ?_
  have hPow : ((L:ℝ)^2)^4*(L:ℝ)^(1-2*r)=(L:ℝ)^(9-2*r) := by
    rw [← pow_mul,← Real.rpow_natCast (L:ℝ),← Real.rpow_add hL]
    congr 1
    push_cast
    ring
  unfold J shiftDelayError
  rw [mul_pow]
  linear_combination (4*Real.pi^2*(635000*120*Real.exp (8*Real.pi))*shiftDelayInverse γ^4*|z|)*hPow

def shiftDelayScore (Q U : ℕ) : ℝ := (U:ℝ)^(4-r)/(Q:ℝ)^(2-r)

def shiftDelayFee (γ : ℝ) (P Q U : ℕ) : ℝ :=
  shiftDelayError γ*rad P*(U:ℝ)^(5-r)*shiftDelayScore Q U

theorem shift_delay_pairGap {ω γ C : ℝ} (a : Assumptions ω 2 γ r 0)
    (reg : Shell.Regime ω 2 γ C r) {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (hSmall : rad P ≤ Shell.small 2 C r) (u : CF.Pair ω) (hu : u.q < u.Q)
    (hJump : (u.q:ℝ)^2 ≤ u.Q) (hAbove : cut P < u.q) {ok : X → Prop} (hok : ok 0) :
    pairGap ω P Q ok (shiftDelayScore Q u.q-shiftDelayFee γ P Q u.q) := by
  let U : ℝ := u.q
  let t := rad P
  let R := (Q:ℝ)^(2-r)
  let A := 4*Real.pi^2
  let E := shiftDelayError γ*U^(9-2*r)*t
  let i : Hidden (cut P) := ⟨u.q,hAbove,1,norm_one⟩
  let f (x : ℝ) := x • i.H
  let G := ‖Shell.actual ω r 0 (f t)-Shell.actual ω r 0 (f (-t))‖
  have hU : 0 < U := u.qpos
  have ht : 0 < t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hP) _
  have hR : 0 < R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hQ) _
  have hA : 0 < A := by unfold A; positivity
  have hHnorm : ‖i.H‖=1 := cosine_norm i.pos i.z i.unit
  have hHidden : proj (cut P) i.H=0 := cosine_hidden i.high i.z i.unit
  have hCos : proj i.L i.H=i.H := cosine_proj i.pos i.z i.unit
  have hProj (x : ℝ) : proj i.L (f x)=f x := by unfold f; rw [map_smul,hCos]
  have hDeriv (x : ℝ) (hx : x ∈ Icc (-t) t) :
      HasDerivWithinAt (fun z => Shell.actual ω r 0 (f z)) (Hidden.v ω r 0 (f x) i) (Icc (-t) t) x := by
    have hFit : ‖f x‖ ≤ t := by unfold f; rw [norm_smul,Real.norm_eq_abs,hHnorm,mul_one]; exact abs_le.mpr hx
    have hh := column_at a reg hSmall i (f x) hFit (hProj x)
    have hAt : HasDerivAt (fun y => Shell.actual ω r 0 (f y)) (Hidden.v ω r 0 (f x) i) x := by
      simpa only [f,zero_add] using Recovery.shift_deriv (f:=(0:X)) (z:=x) (H:=i.H)
        (u:=Shell.actual ω r 0) (by simpa only [f,zero_add] using hh)
    exact hAt.hasDerivWithinAt
  have hGap (x : ℝ) (hx : x ∈ Icc (-t) t) : ‖Hidden.v ω r 0 (f x) i-Hidden.v ω r 0 0 i‖ ≤ E/A := by
    have hcol := shift_delay_column_gap a reg hSmall i x (abs_le.mpr hx)
    apply (le_div_iff₀ hA).mpr
    rw [mul_comm]
    exact hcol.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx)
      (mul_nonneg (shiftDelayError_nonneg γ) (Real.rpow_nonneg hU.le _)))
  have hFlat : ‖Hidden.v ω r 0 0 i‖ = Strip.K ω r u.q := by
    simpa only [Hidden.v,Hidden.H,i,sub_zero] using (cosine_gain reg a.irr le_rfl i.pos 1 norm_one)
  have hG := signed_estimate (Hidden.v ω r 0 0 i) ht.le hDeriv hGap
    (r:=G/2) (by change G ≤ 2*(G/2); linarith)
  rw [hFlat] at hG
  have hRow := shift_delay_linear a.irr u hJump hu
  change U^(4-r) ≤ A*Strip.K ω r u.q at hRow
  have hScore : R*(shiftDelayScore Q u.q-shiftDelayFee γ P Q u.q)=U^(4-r)-E := by
    unfold R shiftDelayFee shiftDelayScore E U t
    have he : (u.q:ℝ)^(5-r)*(u.q:ℝ)^(4-r)=(u.q:ℝ)^(9-2*r) := by
      rw [← Real.rpow_add hU]; congr 1; ring
    rw [mul_sub,show (Q:ℝ)^(2-r)*((u.q:ℝ)^(4-r)/(Q:ℝ)^(2-r))=(u.q:ℝ)^(4-r) by field_simp [hR.ne'],
      show (Q:ℝ)^(2-r)*(shiftDelayError γ*rad P*(u.q:ℝ)^(5-r)*((u.q:ℝ)^(4-r)/(Q:ℝ)^(2-r))) =
        shiftDelayError γ*rad P*((u.q:ℝ)^(5-r)*(u.q:ℝ)^(4-r)) by field_simp [hR.ne'],he]
    ring
  have hPaid := mul_le_mul_of_nonneg_left hRow (show 0 ≤ 2*t by positivity)
  have hGG := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2*A by positivity)
  have hGE : 2*A*(G/2+t*(E/A))=A*G+2*t*E := by field_simp [hA.ne']
  rw [hGE] at hGG
  have hNorm : 2*t*(U^(4-r)-E)/A ≤ G := by
    apply (div_le_iff₀ hA).mpr
    nlinarith only [hPaid,hGG]
  refine ⟨0,f t,f (-t),hok,?_,?_,?_,?_,?_⟩
  · unfold f; rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,hHnorm,mul_one]
  · unfold f; rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht,hHnorm,mul_one]
  · unfold f; rw [map_smul,hHidden,smul_zero]
  · unfold f; rw [map_smul,hHidden,smul_zero]
  · change 2*(t*R/A)*(shiftDelayScore Q u.q-shiftDelayFee γ P Q u.q) ≤ G
    rw [show 2*(t*R/A)*(shiftDelayScore Q u.q-shiftDelayFee γ P Q u.q) =
      2*t*(R*(shiftDelayScore Q u.q-shiftDelayFee γ P Q u.q))/A by ring,hScore]
    exact hNorm

theorem shift_bounded_delay_pairGap_eventually {ω γ C : ℝ} (a : Assumptions ω 2 γ r 0)
    (reg : Shell.Regime ω 2 γ C r) (P Q n : ℕ → ℕ) (ok : ℕ → X → Prop)
    (hPtop : Tendsto (fun j => (P j:ℝ)) atTop atTop)
    (hUtop : Tendsto (fun j => (CF.den a.irr (n j):ℝ)) atTop atTop)
    (hJump : ∀ᶠ j in atTop, 0 < P j ∧ 0 < Q j ∧ 1 ≤ n j ∧ cut (P j) < CF.den a.irr (n j) ∧
      (CF.den a.irr (n j):ℝ)^2 ≤ (CF.den a.irr (n j+1):ℝ) ∧ ok j 0)
    {L : ℝ} (_hL : 0 ≤ L)
    (hDelay : ∀ᶠ j in atTop, shiftDelayScore (Q j) (CF.den a.irr (n j)) ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, pairGap ω (P j) (Q j) (ok j) (shiftDelayScore (Q j) (CF.den a.irr (n j))-ε) := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.004)).comp hPtop
  have hT : Tendsto (fun j => rad (P j)) atTop (𝓝 0) := ht
  have hFit := hT.eventually (eventually_lt_nhds (Shell.small_pos 2 reg.positive r))
  have hc := shiftDelayError_nonneg γ
  let A := shiftDelayError γ*L
  have hLim : Tendsto (fun j => A*(CF.den a.irr (n j):ℝ)^(5-r)) atTop (𝓝 0) := by
    simpa only [mul_zero,neg_sub,Function.comp_def] using
      ((tendsto_rpow_neg_atTop (show 0 < r-5 by norm_num [r])).comp hUtop).const_mul A
  filter_upwards [hJump,hDelay,hFit,hT.eventually (eventually_lt_nhds zero_lt_one),
    hLim.eventually (eventually_lt_nhds hε)] with j hj hDj hFj htj hLj
  obtain ⟨hp,hq,hn,hHidden,hSize,hOk⟩ := hj
  let u := CF.pair a.irr (n j)
  have hu : u.q < u.Q := Fixed.strict a.irr hn
  have hsize : (u.q:ℝ)^2 ≤ u.Q := hSize
  have hdoor : cut (P j) < u.q := hHidden
  have hFee : shiftDelayFee γ (P j) (Q j) u.q ≤ ε := by
    have hs : 0 ≤ shiftDelayScore (Q j) u.q := by unfold shiftDelayScore; positivity
    have ht : 0 ≤ rad (P j) := by unfold rad crossoverT; positivity
    have hu₅ := Real.rpow_nonneg u.qpos.le (5-r)
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left htj.le hc) (show shiftDelayScore (Q j) u.q ≤ L from hDj)
      hs (mul_nonneg hc (zero_le_one : 0≤(1:ℝ)))
    unfold shiftDelayFee
    have hv := mul_le_mul_of_nonneg_right hh hu₅
    change A*(u.q:ℝ)^(5-r) < ε at hLj
    unfold A at hLj
    nlinarith only [hv,hLj]
  obtain ⟨G,f,g,hG,hf,hg,hfp,hgp,hh⟩ := shift_delay_pairGap a reg hp hq hFj.le u hu hsize hdoor hOk
  refine ⟨G,f,g,hG,hf,hg,hfp,hgp,?_⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hFee _) (mul_nonneg (by norm_num)
    (scale_pos hp hq).le)).trans hh

theorem shift_sparsePairs_delay_pairGap_eventually {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {C : ℝ} (reg : Shell.Regime ω 2 1 C r) (ok : ℕ → X → Prop) (hOk : ∀ j, ok j 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, pairGap ω (h.P j) (h.Q j) (ok j) (shiftDelayScore (h.Q j) (h.U (j+1))-ε) := by
  have hPQ (j : ℕ) : h.P j ≤ h.Q j := den_mono hw (Nat.le_succ _)
  have hQU (j : ℕ) : h.Q j ≤ h.U (j+1) := den_mono hw (h.separated j)
  have hU : Tendsto (fun j => (h.U (j+1):ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.cast_le.mpr ((hPQ j).trans (hQU j))) (Flow.p_top h)
  have hjump : ∀ᶠ j in atTop, 0 < h.P j ∧ 0 < h.Q j ∧ 1 ≤ h.index (j+1) ∧
      cut (h.P j) < h.U (j+1) ∧ (h.U (j+1):ℝ)^2 ≤ (CF.den hw (h.index (j+1)+1):ℝ) ∧ ok j 0 := by
    filter_upwards [crossover_bracket h] with j hj
    have hp : 0 < h.P j := SparsePairs.den_pos hw _
    have hk : 0 < crossoverK (h.P j) := hp.trans_le hj.1
    refine ⟨hp,SparsePairs.den_pos hw _,(Nat.le_add_right _ _).trans (h.index_ge (j+1)),
      (Nat.sub_lt hk (by decide)).trans_le (hj.2.trans (hQU j)),?_,hOk j⟩
    exact_mod_cast (h.P_bounds (j+1)).1
  have hd : ∀ᶠ j in atTop, shiftDelayScore (h.Q j) (h.U (j+1)) ≤ 1 :=
    Eventually.of_forall fun j => (div_le_one₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (SparsePairs.den_pos hw _)) _)).mpr (h.delay_eq j)
  exact shift_bounded_delay_pairGap_eventually h.data reg h.P h.Q (fun j => h.index (j+1)) ok
    (Flow.p_top h) hU hjump zero_le_one hd hε

theorem shift_pairGap_of_le {ω : ℝ} {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    {ok : X → Prop} {x y : ℝ} (hxy : x ≤ y) (hh : pairGap ω P Q ok y) : pairGap ω P Q ok x := by
  obtain ⟨G,f,g,ho,hf,hg,hfp,hgp,hGap⟩ := hh
  exact ⟨G,f,g,ho,hf,hg,hfp,hgp,(mul_le_mul_of_nonneg_left hxy
    (mul_nonneg (by norm_num) (scale_pos hP hQ).le)).trans hGap⟩

theorem shift_pairGap_max {ω : ℝ} {P Q : ℕ} {ok : X → Prop} {x y : ℝ}
    (hx : pairGap ω P Q ok x) (hy : pairGap ω P Q ok y) : pairGap ω P Q ok (max x y) := by
  rcases le_total x y with hxy|hyx
  · simpa only [max_eq_right hxy] using hy
  · simpa only [max_eq_left hyx] using hx

end KAM.Supplement
