import KAM.Supplement.WideJetRates
import KAM.Supplement.JetTheorem
import KAM.Supplement.JetSmall
import KAM.Supplement.DelayedGeometry

/-! Two physical derivative tests, including the slice estimate, with a general initial segment. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter
open scoped Topology

open scoped Classical ComplexConjugate

variable {ω : ℝ} {P Q N : ℕ} {G : X}

theorem jet_seedR {ω τ γ C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω τ γ C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : X) (N : ℕ), ‖G‖ ≤ Shell.small τ C r →
      jetGood N (jetU ω G) jetWidth (K*(N:ℝ)^4*jetA ω G N) ∧
        jetGood N (jetV ω G) jetWidth (K*(N:ℝ)^4*jetC ω G N) := by
  obtain ⟨K,hK,hCost⟩ := jet_global_singleR sp (c := 1/512) (by norm_num)
  refine ⟨jetSeedConstant K,by unfold jetSeedConstant; positivity,?_⟩
  intro G N hG
  have hcw : 0 ≤ jetWidth := by norm_num [jetWidth]
  have hA (n : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :=
    (jet_seed_column reg hw hG n ha (hCost (n+1) (Nat.succ_pos n))).1
  have hC (n : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :=
    (jet_seed_column reg hw hG n ha (hCost (n+1) (Nat.succ_pos n))).2
  have hK0 : 0 ≤ jetSeedConstant K := by unfold jetSeedConstant; positivity
  have hQ (n : ℕ) (hn : n < N) : (((n+1:ℕ):ℝ)^4) ≤ (N:ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.succ_le_of_lt hn)) _
  have hA' := jet_aggregate reg hw hG (N := N) (fun _ => 1) (fun _ => 0) hcw
    (b := fun i => jetSeedConstant K*(N:ℝ)^4*jetATerm ω G i)
    (fun i _ => mul_nonneg (mul_nonneg hK0 (by positivity)) (jetATerm_nonneg _ _ _)) rfl
    (by intro _ _; simp) (fun n hn a ha => ?_)
  · have hC' := jet_aggregate reg hw hG (N := N) (jetEdgeMode ω) (fun _ => 0) hcw
      (b := fun i => jetSeedConstant K*(N:ℝ)^4*jetCTerm ω G i)
      (fun i _ => mul_nonneg (mul_nonneg hK0 (by positivity)) (jetCTerm_nonneg _ _ _)) rfl
      (by intro _ _; simp) (fun n hn a ha => ?_)
    · unfold jetGood jetFamily at hA' hC'
      simp only [jetId_apply,jetEdgeMode_apply,sub_zero,← Finset.mul_sum] at hA' hC'
      exact ⟨hA',hC'⟩
    · simp only [jetEdgeMode_apply,sub_zero]
      exact ⟨(hC n a ha).1,(hC n a ha).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hQ n hn) hK0) (jetCTerm_nonneg _ _ _))⟩
  · simp only [jetId_apply,sub_zero]
    exact ⟨(hA n a ha).1,(hA n a ha).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hQ n hn) hK0) (jetATerm_nonneg _ _ _))⟩

theorem jet_uniformR {ω γ C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 γ C r) :
    ∃ K J : ℝ, 0 < K ∧ 0 < J ∧ ∀ (G : X) (N : ℕ) (t : ℝ),
      ‖G‖ ≤ t → t ≤ Shell.small 2 C r → J*t ≤ 1/2 → (J*t)^2200*(N:ℝ)^4 ≤ 1 →
        jetGood N (jetU ω G) (1/128) (K*jetA ω G N) ∧
          jetGood N (jetV ω G) (1/128) (K*jetC ω G N) := by
  let w : ℝ := jetWidth/(2*2200)
  let d : ℝ := w/4
  have hw₀ : 0 < w := by norm_num [w,jetWidth]
  have hd : 0 < d := by positivity
  obtain ⟨K₀,hK₀,hSeed⟩ := jet_seedR sp reg
  obtain ⟨K₁,hK₁,hGlob⟩ := jet_global_singleR sp hd
  let c₁ := Real.exp (4*Real.pi)*(4960/d+120)*K₁^2
  let c₂ := jetEdgeConstant d K₁ γ
  let J := max c₁ c₂
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hJ : 0 < J := hc₁.trans_le (le_max_left _ _)
  refine ⟨2*jetLinearConstant+K₀,J,add_pos (mul_pos (by norm_num) jetLinearConstant_pos) hK₀,hJ,?_⟩
  intro G N t hG ht hb he
  have ht₀ : 0 ≤ t := (norm_nonneg _).trans hG
  let A := jetA ω G N
  let B := jetC ω G N
  have hA : 0 ≤ A := jetA_nonneg _ _ _
  have hB : 0 ≤ B := jetC_nonneg _ _ _
  let Pred c x := 0 ≤ x ∧ jetGood N (jetU ω G) c (x*A) ∧ jetGood N (jetV ω G) c (x*B)
  have hmono {c x y : ℝ} (hle : x ≤ y) (h : Pred c x) : Pred c y :=
    ⟨h.1.trans hle,jetGood_mono (mul_le_mul_of_nonneg_right hle hA) h.2.1,
      jetGood_mono (mul_le_mul_of_nonneg_right hle hB) h.2.2⟩
  have hstart : Pred jetWidth (K₀*(N:ℝ)^4) := by
    exact ⟨by positivity,hSeed G N (hG.trans ht)⟩
  have hstep (i : ℕ) (hi : i < 2200) (x : ℝ) (hx : Pred (jetWidth-(i:ℝ)*w) x) :
      Pred (jetWidth-((i+1:ℕ):ℝ)*w) (jetLinearConstant+J*t*x) := by
    have hβ : 0 ≤ jetWidth-((i+1:ℕ):ℝ)*w := by
      have hI : ((i+1:ℕ):ℝ) ≤ 2200 := by exact_mod_cast Nat.succ_le_of_lt hi
      dsimp [w]
      norm_num [jetWidth] at *
      linarith
    have hα : jetWidth-(i:ℝ)*w ≤ jetWidth := sub_le_self _ (by positivity)
    have hgap : ((jetWidth-(i:ℝ)*w)-(jetWidth-((i+1:ℕ):ℝ)*w))/4 = d := by
      push_cast
      dsimp [d]
      ring
    have h := jet_boot_step reg hw hG ht hd hgap hβ hα hK₁.le hGlob hx.2.1 hx.2.2
      (mul_nonneg hx.1 hA) (mul_nonneg hx.1 hB)
    have hb₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show c₁ ≤ J from le_max_left _ _) ht₀) hx.1
    have hb₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show c₂ ≤ J from le_max_right _ _) ht₀) hx.1
    refine ⟨add_nonneg jetLinearConstant_pos.le (mul_nonneg (mul_nonneg hJ.le ht₀) hx.1),
      jetGood_mono ?_ h.1,jetGood_mono ?_ h.2⟩
    · have hh := mul_le_mul_of_nonneg_right hb₁ hA
      change jetLinearConstant*A + c₁*t*(x*A) ≤ (jetLinearConstant+J*t*x)*A
      nlinarith only [hh]
    · have hh := mul_le_mul_of_nonneg_right hb₂ hB
      change jetLinearConstant*B + c₂*t*(x*B) ≤ (jetLinearConstant+J*t*x)*B
      nlinarith only [hh]
  have h := jet_recurrence Pred (N := 2200) (b := J*t) jetLinearConstant_pos.le hb
    (fun _ _ _ => hmono) hstart hstep
  have hInner : jetWidth-((2200:ℕ):ℝ)*w = 1/128 := by norm_num [w,jetWidth]
  rw [hInner] at h
  have hrem := mul_le_mul_of_nonneg_left he hK₀.le
  have hbound : 2*jetLinearConstant+(J*t)^2200*(K₀*(N:ℝ)^4) ≤ 2*jetLinearConstant+K₀ := by
    calc
      _ = 2*jetLinearConstant+K₀*((J*t)^2200*(N:ℝ)^4) := by ring
      _ ≤ _ := by linarith only [hrem]
  exact (hmono hbound h).2

theorem jet_rad_tendstoR {ω : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw) :
    Tendsto (fun j => rad (sp.P j)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.004)).comp sp.p_top

theorem jet_crossover_seed_okR {ω : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw) (J : ℝ) : ∀ᶠ j in atTop,
    J*rad (sp.P j) ≤ 1/2 ∧ (J*rad (sp.P j))^2200*(cut (sp.P j):ℝ)^4 ≤ 1 := by
  have hT : Tendsto (fun j => J*rad (sp.P j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (jet_rad_tendstoR sp)
  have hT' : Tendsto (fun j => (16*J^2200)*(sp.P j:ℝ)^(-1.92:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1.92)).comp sp.p_top)
  filter_upwards [(tendsto_order.mp hT).2 (1/2) (by norm_num),
    (tendsto_order.mp hT').2 1 zero_lt_one, sp.crossover_bracket] with j hSmall hSmall' hj
  refine ⟨hSmall.le,?_⟩
  let P : ℝ := sp.P j
  have hP : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hQ : (sp.Q j:ℝ) ≤ 2*P^(1.72:ℝ) := (sp.Q_bounds j).2
  have hCut : (cut (sp.P j):ℝ) ≤ sp.Q j := Nat.cast_le.mpr (Nat.sub_le _ _ |>.trans hj.2)
  have hfour : (cut (sp.P j):ℝ)^4 ≤ (2*P^(1.72:ℝ))^4 :=
    pow_le_pow_left₀ (by positivity) (hCut.trans hQ) _
  refine ((mul_le_mul_of_nonneg_left hfour (by positivity : 0 ≤ (J*rad (sp.P j))^2200)).trans_eq ?_).trans
    hSmall'.le
  change (J*(P^(-0.004:ℝ)))^2200*(2*P^(1.72:ℝ))^4 = (16*J^2200)*P^(-1.92:ℝ)
  rw [mul_pow,mul_pow,
    show (P^(-0.004:ℝ))^2200 = P^(-8.8:ℝ) by
      rw [← Real.rpow_natCast (P^(-0.004:ℝ)) 2200,← Real.rpow_mul hP.le]; norm_num,
    show (P^(1.72:ℝ))^4 = P^(6.88:ℝ) by
      rw [← Real.rpow_natCast (P^(1.72:ℝ)) 4,← Real.rpow_mul hP.le]; norm_num]
  calc
    _ = 16*J^2200*(P^(-8.8:ℝ)*P^(6.88:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hP]; norm_num

theorem jet_uniform_crossoverR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (sp.P j) →
      jetGood (cut (sp.P j)) (jetU ω G) (1/128) (K*jetA ω G (cut (sp.P j))) ∧
        jetGood (cut (sp.P j)) (jetV ω G) (1/128) (K*jetC ω G (cut (sp.P j))) := by
  obtain ⟨K,J,hK,_,hPhys⟩ := jet_uniformR sp reg
  refine ⟨K,hK,?_⟩
  filter_upwards [jet_crossover_seed_okR sp J,
    (tendsto_order.mp (jet_rad_tendstoR sp)).2 _ (Shell.small_pos 2 reg.positive r)] with j hj ht
  exact fun G hG => hPhys G _ _ hG ht.le hj.1 hj.2

theorem jet_slice_errorR {ω C η : ℝ} (reg : Shell.Regime ω 2 η C r)
    {hw : Irrational ω} (sp : ReadyPairs hw) {N H : ℕ} (hHN : H ≤ N)
    (j : ℕ) (hNQ : (N:ℝ) ≤ 2*(sp.Q j:ℝ)) {G : X} (hG : ‖G‖ ≤ Shell.small 2 C r)
    {K B : ℝ} (hCost : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ 2*(sp.Q j:ℝ) →
      SingleCost ω ((1/512:ℝ)/(L:ℝ)) (K*jetScale (sp.P j) (sp.Q j) L))
    (hU : jetGood N (jetU ω G) (1/128) B) :
    let u := axis ω r 0 (proj N G)-axis ω r 0 (proj H G) -
      flat ω (Jet.unpack r (proj N G-proj H G))
    let C₁ := Real.exp (4*Real.pi)*(4960/(1/512:ℝ)+120)
    Mem 0 u ∧ size 0 u ≤
      ∑ n ∈ Finset.Ico H N, C₁*(K*jetScale (sp.P j) (sp.Q j) (n+1))^2*
        jetMass G (n+1)*((n+1:ℕ):ℝ)*B := by
  let u n := jetFamily ω G (fun _ => 1)
    (fun f => Coeff.diagonal (jetFlatMode ω) (Jet.unpack r f)) n 0
  let C₁ := Real.exp (4*Real.pi)*(4960/(1/512:ℝ)+120)
  have hStep (n : ℕ) (hn : n < N) :
      Mem 0 (u (n+1)-u n) ∧ size 0 (u (n+1)-u n) ≤
        C₁*(K*jetScale (sp.P j) (sp.Q j) (n+1))^2*jetMass G (n+1)*((n+1:ℕ):ℝ)*B := by
    have hq : ((n+1:ℕ):ℝ) ≤ 2*(sp.Q j:ℝ) := (Nat.cast_le.mpr (Nat.succ_le_of_lt hn)).trans hNQ
    have hc := @hCost (n+1) (Nat.succ_pos n) hq
    have h := jet_diagonal_increment reg hw hG n (fun _ => 1) (flat ω (Jet.unpack r (jetStep G n)))
      (ρ := 0) (a := 1) (B := C₁*(K*jetScale (sp.P j) (sp.Q j) (n+1))^2*
        jetMass G (n+1)*((n+1:ℕ):ℝ)*B) ⟨by norm_num,le_rfl⟩ (fun a ha => ?_)
    · simp only [u,jetFamily,jetId_apply,jetPrefix_zero,jetPrefix_one,jet_flat_mode] at h ⊢
      rw [← jet_flat_mode,← jet_flat_mode,sub_sub_sub_comm,← map_sub,← map_sub,← jetStep,
        jet_flat_mode]
      simpa only [Complex.ofReal_one,one_smul,mul_one] using h
    · have h := (jet_scaled_displacement reg hw hG n ha (β := 0) le_rfl (by norm_num)
          (by norm_num [jetWidth]) (show SingleCost ω (((1/128:ℝ)-0)/4/((n+1:ℕ):ℝ))
            (K*jetScale (sp.P j) (sp.Q j) (n+1)) by
              rw [show ((1/128:ℝ)-0)/4=1/512 by norm_num]; exact @hc)
          (hU n a hn ha).1 (hU n a hn ha).2).1
      simpa only [jetId_apply,zero_div,C₁,show ((1/128:ℝ)-0)/4=1/512 by norm_num] using h
  have h := jet_slice_sum u hHN (fun n _ hn => hStep n hn)
  have hu : u N-u H = axis ω r 0 (proj N G)-axis ω r 0 (proj H G) -
      flat ω (Jet.unpack r (proj N G-proj H G)) := by
    simp only [u,jetFamily,jetPrefix_zero,jetId_apply,sub_sub_sub_comm,map_sub,jet_flat_mode]
    rw [← jet_flat_mode,← jet_flat_mode,← map_sub,jet_flat_mode]
  rwa [hu] at h

theorem jet_physical_prefixesR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (sp.P j) →
      let N := cut (sp.P j)
      let u := jetU ω G
      let v := jetV ω G
      (jetGood N u 0 (K*jetA ω G N)) ∧
      (jetGood N (fun n a => D (u n a-flat ω (Jet.unpack r (jetPrefix G n a)))) 0
        (K*(sp.P j:ℝ)^(0.491:ℝ)*jetA ω G N)) ∧
      (jetGood N (fun n a => v n a-D (solveMinus ω (Jet.unpack r (jetPrefix G n a)))) 0
        (K*rad (sp.P j)*jetC ω G N)) := by
  obtain ⟨K₀,hK₀,hU⟩ := jet_uniform_crossoverR sp reg
  obtain ⟨K₁,hK₁,hRefined⟩ := jet_refined_singleR sp
  obtain ⟨K₂,hK₂,hGlobal⟩ := jet_global_singleR sp (c := 1/512) (by norm_num)
  let c₁ := (Real.exp (4*Real.pi)*(4960/(1/512:ℝ)+120)/(1/512:ℝ))*K₁^2
  let c₂ := jetEdgeConstant (1/512) K₂ sp.γ
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by have := sp.γ_pos; dsimp [c₂,jetEdgeConstant]; positivity
  let K := K₀+4*c₁*K₀+c₂*K₀
  have hK : 0 < K := by positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hU, sp.crossover_bracket,
    (tendsto_order.mp (jet_rad_tendstoR sp)).2 _ (Shell.small_pos 2 reg.positive r)] with j hU hCut ht
  intro G hG
  let P : ℝ := sp.P j
  let N := cut (sp.P j)
  let A := jetA ω G N
  let E := jetC ω G N
  have hA : 0 ≤ A := jetA_nonneg _ _ _
  have hE : 0 ≤ E := jetC_nonneg _ _ _
  have hP : 0 < P := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hPQ : (sp.Q j:ℝ) ≤ 2*P^(1.72:ℝ) := (sp.Q_bounds j).2
  have hNQ : N ≤ sp.Q j := (Nat.sub_le _ _).trans hCut.2
  have hSmall := hG.trans ht.le
  have hWU := (hU G hG).1
  have hWV := (hU G hG).2
  have hT (n : ℕ) (hn : n < N) : ((n+1:ℕ):ℝ) ≤ 2*(sp.Q j:ℝ) := by
    have hle : (n+1:ℕ) ≤ sp.Q j := (Nat.succ_le_of_lt hn).trans hNQ
    exact (Nat.cast_le.mpr hle).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  let b₁ n := 4*c₁*P^(0.495:ℝ)*(((n+1:ℕ):ℝ)^r*jetMass G (n+1))*(K₀*A)
  let b₂ n := c₂*(((n+1:ℕ):ℝ)^5*jetMass G (n+1))*(K₀*E)
  have hb₁ (n : ℕ) : 0 ≤ b₁ n := by
    have h := jetMass_nonneg G (n+1)
    dsimp [b₁]
    positivity
  have hb₂ (n : ℕ) : 0 ≤ b₂ n := by
    have h := jetMass_nonneg G (n+1)
    dsimp [b₂]
    positivity
  have hgap : ((1/128:ℝ)-0)/4=1/512 := by norm_num
  have hReal : jetGood N (jetU ω G) 0 (K*A) := by
    intro n a hn ha
    have h := hWU n a hn ha
    have hl : 0 ≤ (1/128:ℝ)/((n+1:ℕ):ℝ) := by positivity
    have hKadd : 0 ≤ 4*c₁*K₀+c₂*K₀ := by positivity
    have hb : K₀*A ≤ K*A := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [hKadd]) hA
    simpa only [zero_div] using ⟨(h.1.restrict hl).1,(h.1.restrict hl).2.trans (h.2.trans hb)⟩
  have hu := jet_aggregate reg hw hSmall (N := N) mode
    (fun g => Coeff.diagonal (jetFlatPrimeMode ω) (Jet.unpack r g)) (c := 0) le_rfl (b := b₁)
    (fun n _ => hb₁ n) (jet_linear_ref_zero _) (jet_linear_ref_path G _) (fun n hn a ha => ?_)
  · have hv := jet_aggregate reg hw hSmall (N := N) (jetEdgeMode ω)
      (fun g => Coeff.diagonal (jetLinearEdgeMode ω) (Jet.unpack r g)) (c := 0) le_rfl (b := b₂)
      (fun n _ => hb₂ n) (jet_linear_ref_zero _) (jet_linear_ref_path G _) (fun n hn a ha => ?_)
    · refine ⟨hReal,jetGood_mono (B := ∑ n ∈ Finset.range N, b₁ n) ?_ ?_,
        jetGood_mono (B := ∑ n ∈ Finset.range N, b₂ n) ?_ ?_⟩
      · simp only [b₁,← Finset.mul_sum,← Finset.sum_mul,jetMass_sum]
        have hProj := (Wiener.proj_norm N G).trans hG
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProj (by positivity))
          (mul_nonneg hK₀.le hA)).trans ?_
        change 4*c₁*P^(0.495:ℝ)*P^(-0.004:ℝ)*(K₀*A) ≤ K*P^(0.491:ℝ)*A
        rw [mul_assoc (4*c₁),← Real.rpow_add hP,show (0.495:ℝ)+(-0.004)=0.491 by norm_num]
        have hKadd : 0 ≤ c₂*K₀ := by positivity
        have hKK : 4*c₁*K₀ ≤ K := by dsimp [K]; linarith only [hKadd,hK₀]
        have hh := mul_le_mul_of_nonneg_right hKK (show 0 ≤ P^(0.491:ℝ)*A by positivity)
        nlinarith only [hh]
      · intro n a hn ha
        have h := hu n a hn ha
        rw [jetFamily,jet_flat_prime] at h
        simpa only [jetU,D,map_sub] using h
      · simp only [b₂,← Finset.mul_sum,← Finset.sum_mul]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((jet_qfive_sum G N).trans hG) hc₂)
          (mul_nonneg hK₀.le hE)).trans ?_
        have hKadd : 0 ≤ 4*c₁*K₀ := by positivity
        have hKK : c₂*K₀ ≤ K := by dsimp [K]; linarith only [hKadd,hK₀]
        have hh := mul_le_mul_of_nonneg_right hKK
          (show 0 ≤ rad (sp.P j)*E by unfold rad Profile.crossoverT; positivity)
        nlinarith only [hh]
      · intro n a hn ha
        have h := hv n a hn ha
        rw [jetFamily,jet_edge_prime,jetEdgeMode_apply] at h
        simpa only [jetV,jetU] using h
    · have h := jet_scaled_edge reg hw hSmall n ha le_rfl (by norm_num) (by norm_num [jetWidth])
        hK₂.le (by rw [hgap]; exact @hGlobal (n+1) (Nat.succ_pos n))
        (hWV n a hn ha).1 (hWV n a hn ha).2
      simp only [jet_edge_prime,jetEdgeMode_apply,← map_sub (Coeff.diagonal mode)]
      refine ⟨h.1,h.2.trans_eq ?_⟩
      rw [hgap]
      dsimp [b₂,c₂]
      ring
  · have h := (jet_scaled_displacement reg hw hSmall n ha le_rfl (by norm_num) (by norm_num [jetWidth])
      (by rw [hgap]; exact @hRefined j (n+1) (Nat.succ_pos n) (hT n hn))
      (hWU n a hn ha).1 (hWU n a hn ha).2).2
    simp only [jet_flat_prime,← map_sub (Coeff.diagonal mode)]
    refine ⟨h.1,h.2.trans ?_⟩
    rw [hgap]
    have hBudget := jet_scale_budget (Nat.cast_pos.mp hP) (Nat.succ_pos n) hPQ
    have hcoef : 0 ≤ c₁*jetMass G (n+1)*(K₀*A) :=
      mul_nonneg (mul_nonneg hc₁ (jetMass_nonneg _ _)) (mul_nonneg hK₀.le hA)
    have hbound := mul_le_mul_of_nonneg_left hBudget hcoef
    dsimp [c₁,b₁] at hbound ⊢
    nlinarith only [hbound]

theorem physicalJetsR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (sp.P j) →
      let N := cut (sp.P j)
      let u := axis ω r 0 (proj N G)
      let F := Jet.unpack r (proj N G)
      let E₁ := D (u-flat ω F)
      let E₂ := D (edgeDifference ω u-solveMinus ω F)
      (Mem 0 u ∧ size 0 u ≤ K*jetA ω G N) ∧
      (Mem 0 E₁ ∧ size 0 E₁ ≤ K*(sp.P j:ℝ)^(0.491:ℝ)*jetA ω G N) ∧
      (Mem 0 E₂ ∧ size 0 E₂ ≤ K*rad (sp.P j)*jetC ω G N) := by
  obtain ⟨K,hK,h⟩ := jet_physical_prefixesR sp reg
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with j hj
  intro G hG
  generalize he : cut (sp.P j) = N
  have hh := hj G hG
  simp only [he] at hh
  cases N with
  | zero =>
    have hz : edgeDifference ω (0:Seq) = 0 := by
      funext i
      simp [jet_edge_apply]
    simp only [jet_proj_zero,jet_axis_zero hw r,map_zero,flat,inverse,if_true,
      Bool.false_eq_true,if_false,solvePlus,solveMinus,neg_zero,hz,sub_zero,D]
    simp [jetA,jetC,mem_zero,size_zero]
  | succ n =>
    have ha : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
    have hu := hh.1 n 1 (Nat.lt_succ_self n) ha
    have h₁ := hh.2.1 n 1 (Nat.lt_succ_self n) ha
    have h₂ := hh.2.2 n 1 (Nat.lt_succ_self n) ha
    simpa only [jetU,jetV,jetPrefix_one,zero_div,D,map_sub] using And.intro hu (And.intro h₁ h₂)

theorem jet_small_linearR {ω C : ℝ} {hw : Irrational ω} (sp : ReadyPairs hw)
    (reg : Shell.Regime ω 2 sp.γ C r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ G : X, ‖G‖ ≤ rad (sp.P j) →
      let P := sp.P j
      let N := cut P
      let H := ⌊(P:ℝ)^(0.8:ℝ)⌋₊
      let u := axis ω r 0 (proj N G)-axis ω r 0 (proj H G) - flat ω (Jet.unpack r (proj N G-proj H G))
      H ≤ N → jetA ω G N ≤ (P:ℝ)^(-1.147:ℝ) →
        Mem 0 u ∧ (sp.Q j:ℝ)*size 0 u ≤ K*(P:ℝ)^(-0.000599:ℝ) := by
  obtain ⟨K₀,hK₀,hUG⟩ := jet_uniform_crossoverR sp reg
  obtain ⟨K₁,hK₁,hCost⟩ := jet_refined_singleR sp
  let C₁ := Real.exp (4*Real.pi)*(4960/(1/512:ℝ)+120)
  let K := 8*C₁*K₁^2*K₀
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hUG,sp.crossover_bracket,
    (tendsto_order.mp (jet_rad_tendstoR sp)).2 _ (Shell.small_pos 2 reg.positive r)] with j hUG hCut hR
  intro G hG
  dsimp only
  intro HN hA
  let P := sp.P j
  let Q := sp.Q j
  let p : ℝ := P
  let N := cut P
  let H := ⌊p^(0.8:ℝ)⌋₊
  let B := K₀*jetA ω G N
  have hQN : (N:ℝ) ≤ 2*(Q:ℝ) :=
    (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hCut.2)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hu := jet_slice_errorR reg sp HN j hQN (hG.trans hR.le) (hCost j) (hUG G hG).1
  refine ⟨hu.1,(mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg _)).trans ?_⟩
  let b n := C₁*(K₁*jetScale P Q (n+1))^2*jetMass G (n+1)*((n+1:ℕ):ℝ)*B
  change (Q:ℝ)*(∑ n ∈ Finset.Ico H N, b n) ≤ K*p^(-0.000599:ℝ)
  have hQ := (sp.Q_bounds j).2
  have hp : 0 < P := ReadyPairs.den_pos hw _
  have hT : 0 < rad P := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp) _
  apply le_of_mul_le_mul_right _ hT
  rw [mul_right_comm,Finset.mul_sum]
  let ca := C₁*K₁^2*K₀
  let E := p^(-0.000599:ℝ)
  have hca : 0 ≤ ca := by dsimp [ca]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hRow (i : ℕ) (hi : i ∈ Finset.Ico H N) :
      ((Q:ℝ)*rad P)*b i ≤ K*E*(((i+1:ℕ):ℝ)^r*jetMass G (i+1)) := by
    have hiH : p^(0.8:ℝ) ≤ ((i+1:ℕ):ℝ) := (Nat.lt_floor_add_one _).le.trans (by
      change (H:ℝ)+1 ≤ ((i+1:ℕ):ℝ)
      rw [Nat.cast_succ]
      exact add_le_add (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1) le_rfl)
    have hP := jet_small_power hp (Nat.succ_pos i) hQ hiH
    have hMass := jetMass_nonneg G (i+1)
    have hh := mul_le_mul_of_nonneg_right hA (show 0 ≤ (Q:ℝ)*rad P * C₁ *
      (K₁*jetScale P Q (i+1))^2*jetMass G (i+1)*((i+1:ℕ):ℝ)*K₀ by positivity)
    have hh' := mul_le_mul_of_nonneg_left hP (show 0 ≤ ca*jetMass G (i+1) by positivity)
    dsimp [b,B,ca,K,E] at hh hh' ⊢
    unfold rad Profile.crossoverT at hh ⊢
    nlinarith only [hh,hh']
  refine (Finset.sum_le_sum hRow).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK.le hE)
  refine le_trans ?_ ((Wiener.proj_norm N G).trans hG)
  rw [← jetMass_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    (fun i _ _ => mul_nonneg (by positivity) (jetMass_nonneg _ _))

end KAM.Supplement
